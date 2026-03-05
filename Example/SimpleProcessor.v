From Stdlib Require Import String List ZArith Zmod.
Require Import Guru.Library Guru.Syntax Guru.Semantics Guru.Notations Guru.Theorems Guru.Ltacs.

Set Implicit Arguments.
Unset Strict Implicit.
Set Asymmetric Patterns.

Import ListNotations.

Section SimpleProcessor.
  Local Open Scope string.

  Variable InstMem DataMem: Kind.
  Variable Addr: Kind.
  Variable Inst: Kind.

  Variable PcInit: type Addr.
  Variable InstMemInit: type InstMem.
  Variable DataMemInit: type DataMem.
  
  Variable getInst: forall ty, ty Addr -> ty InstMem -> Expr ty Inst.
  Variable execInst: forall ty, ty Addr -> ty Inst -> ty DataMem -> Expr ty DataMem.
  Variable nextPc: forall ty, ty Addr -> ty Inst -> ty DataMem -> Expr ty Addr.

  Section Spec.
    Definition specRegs :=
      [ ("pc", Build_Reg Addr PcInit);
        ("instMem", Build_Reg InstMem InstMemInit);
        ("dataMem", Build_Reg DataMem DataMemInit) ].

    Definition specDecl := {|modRegs := specRegs;
                             modMems := [];
                             modRegUs := [];
                             modMemUs := [];
                             modSends := [("pc", Addr)];
                             modRecvs := []|}.

    Definition specMl := getModLists specDecl.

    Local Open Scope guru_scope.

    Definition specProc ty: Action ty specMl (Bit 0) :=
      ( RegRead insts <- "instMem" in specMl;
        RegRead pc <- "pc" in specMl;
        Put "pc" in specMl <- #pc;
        RegRead datas <- "dataMem" in specMl;
        Let inst: Inst <- getInst pc insts;
        Let newDatas: DataMem <- execInst pc inst datas;
        Let newPc: Addr <- nextPc pc inst datas;
        RegWrite "dataMem" in specMl <- #newDatas;
        RegWrite "pc" in specMl <- #newPc;
        Retv ).

    Definition spec: Mod := {|modDecl := specDecl;
                              modActions ty := [ specProc ty; Retv ] |}.
  End Spec.

  Section Implementation.
    Variable PredState: Kind.
    Variable PredStateInit: type PredState.
    Variable predictedPc: forall ty, ty Addr -> ty PredState -> Expr ty Addr.
    Variable updatePredState: forall ty, ty Addr -> ty Addr -> ty PredState -> Expr ty PredState.

    Definition implRegs :=
      [ ("pc", Build_Reg Addr PcInit);
        ("instMem", Build_Reg InstMem InstMemInit);
        ("dataMem", Build_Reg DataMem DataMemInit);
        ("instValid", Build_Reg Bool false);
        ("inst", Build_Reg Inst (Default _));
        ("instPc", Build_Reg Addr (Default _));
        ("predState", Build_Reg PredState PredStateInit);
        ("predPc", Build_Reg Addr PcInit);
        ("redirectValid", Build_Reg Bool false);
        ("redirect", Build_Reg Addr (Default _))].

    Definition implDecl := {|modRegs := implRegs;
                             modMems := [];
                             modRegUs := [];
                             modMemUs := [];
                             modSends := [("pc", Addr)];
                             modRecvs := []|}.

    Definition implMl := getModLists implDecl.

    Local Open Scope guru_scope.
    Definition implFetch ty: Action ty implMl (Bit 0) :=
      ( RegRead predState <- "predState" in implMl;
        RegRead predPc <- "predPc" in implMl;
        RegRead redirectValid <- "redirectValid" in implMl;
        RegRead redirect <- "redirect" in implMl;
        Let fetchPc : Addr <- ITE #redirectValid #redirect #predPc;
        RegRead instValid <- "instValid" in implMl;
        If (Not #instValid) Then (
            RegWrite "redirectValid" in implMl <- ConstBool false;
            RegRead insts <- "instMem" in implMl;
            Let inst: Inst <- getInst fetchPc insts;
            RegWrite "instValid" in implMl <- ConstBool true;
            RegWrite "inst" in implMl <- #inst;
            RegWrite "instPc" in implMl <- #fetchPc;
            Let newPredPc <- predictedPc predPc predState;
            RegWrite "predPc" in implMl <- #newPredPc;
            Retv );
        Retv ).

    Definition implExec ty: Action ty implMl (Bit 0) :=
      ( RegRead instValid <- "instValid" in implMl;
        RegRead inst <- "inst" in implMl;
        RegRead instPc <- "instPc" in implMl;
        RegRead redirectValid <- "redirectValid" in implMl;
        RegRead pc <- "pc" in implMl;
        If #instValid Then (
            If (Not (Eq #instPc #pc)) Then (
                If (Not #redirectValid) Then (
                    RegWrite "redirectValid" in implMl <- ConstBool true;
                    RegWrite "redirect" in implMl <- #pc;
                    RegWrite "instValid" in implMl <- ConstBool false;
                    Retv);
                Retv)
              Else (
                Put "pc" in implMl <- #pc;
                RegRead datas <- "dataMem" in implMl;
                Let newDatas: DataMem <- execInst pc inst datas;
                Let newPc: Addr <- nextPc pc inst datas;
                RegRead predState <- "predState" in implMl;
                Let newPredState: PredState <- updatePredState pc newPc predState;
                RegWrite "dataMem" in implMl <- #newDatas;
                RegWrite "predState" in implMl <- #newPredState;
                RegWrite "pc" in implMl <- #newPc;
                RegWrite "instValid" in implMl <- ConstBool false;
                Retv);
            Retv );
        Retv).

    Definition impl: Mod := {|modDecl := implDecl;
                              modActions ty := [ implExec ty; implFetch ty] |}.

    Section StateRel.
      Variable implStFull: ModStateModDecl implDecl.
      Variable specStFull: ModStateModDecl specDecl.

      Definition specSt := specStFull.(stateRegs).
      Definition implSt := implStFull.(stateRegs).

      Record stateRel: Prop := {
          pcSame: specSt @% "pc" = implSt @% "pc";
          instSameSpec: specSt @% "instMem" = InstMemInit;
          instSameImpl: implSt @% "instMem" = InstMemInit;
          dataSame: specSt @% "dataMem" = implSt @% "dataMem";
          instValidProp:
            implSt @% "instValid" = true ->
            implSt @% "inst" = evalExpr (getInst (implSt @% "instPc") InstMemInit)
        }.
    End StateRel.

    Lemma isSameSends: modSends (modDecl impl) = modSends (modDecl spec).
    Proof.
      reflexivity.
    Defined.

    Lemma isSameRecvs: modRecvs (modDecl impl) = modRecvs (modDecl spec).
    Proof.
      reflexivity.
    Defined.

    Theorem implSpec: TraceInclusion impl spec.
    Proof.
      refine (@StepInclusion impl spec (fun a b => stateRel a b) _ isSameSends isSameRecvs _).
      - (* initRel *)
        intros init1 init1C init2 init2C.
        simplifyInit.
      - (* step *)
        intros a1 old1 new1 puts gets inA semA old2 rel12.
        destruct rel12.
        simpl in inA.
        destruct inA as [? | [? | []]]; subst.
        + (* a1 = implExec *)
          unfold implExec in semA.
          invertSemAction;
          try (useOld old2; fail).
          (* Remaining: execution cases *)
          all: try (useOld old2;
                    try (rewrite instSameImpl0; reflexivity);
                    fail).
          (* execution case: instValid=true, instPc=pc *)
          * exists (specProc type).
            eexists.
            split. { simpl; left; reflexivity. }
            split; cycle 1.
            -- unfold specProc.
               repeat econstructor; simpl; try reflexivity.
               unfold readDiffTupleStr, specSt, implSt in *; simpl in *; subst.
               rewrite pcSame0. reflexivity.
            -- (* Normalize and specialize instValidProp *)
               unfold readDiffTupleStr, specSt, implSt in instValidProp0.
               simpl in instValidProp0.
               simpl in Heqt.
               specialize (instValidProp0 Heqt).
               (* Extract equality from isEq *)
               match type of Heqb with
               | negb ?x = false =>
                 assert (Hxt: x = true) by
                   (destruct x; [reflexivity | simpl in Heqb; discriminate]);
                 clear Heqb;
                 match type of Hxt with
                 | @isEq ?k ?a ?b = true =>
                   destruct (@isEq_BoolSpec k a b) as [Hab|Hab];
                   [| congruence]; clear Hxt
                 end
               end.
               subst.
               unfold readDiffTupleStr, specSt, implSt in
                 pcSame0, instSameSpec0, instSameImpl0, dataSame0.
               simpl in pcSame0, instSameSpec0, instSameImpl0, dataSame0.
               constructor; unfold readDiffTupleStr, specSt, implSt;
               try rewrite instValidProp0; try rewrite Hab;
               simpl; try congruence;
               try (intros; discriminate).
               all: rewrite pcSame0, instSameSpec0, dataSame0; reflexivity.
        + (* a1 = implFetch *)
          unfold implFetch in semA.
          invertSemAction;
          try (useOld old2; fail).
          all: useOld old2;
               unfold specSt, implSt in *;
               try (rewrite instSameImpl0; reflexivity);
               fail.
    Qed.
  End Implementation.
End SimpleProcessor.
