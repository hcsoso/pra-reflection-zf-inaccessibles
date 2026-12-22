import TimeTravelZF.CertificateSessionMinimumSeedProposalBookCancelRule
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)
open Sequence (headEq restEq)

namespace Restore
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Aux Aux.Replay
open Translation (split)
open Opening (R C Rmap Cmap)
open Elevate (Miss run)
open NumberLift (fixed body parts head rewrite canonical renameCtx pairCtx unpairCtx)
variable {m g : Term n}

open TreeScan.Rename (depth act)
open TreeScan.Rename.Target (entry atPair atRoof atBank atRow atNumEq atLt atNeg atJoin atExists)
open Elevate (tagMap joinMap)
open ObjectRoom
open Script.Scan (nonzeroTerm)
open TreeScan.Travel (plus)

def space (h : Proof Δ (pre m d x)) : Rename.Room Δ (lifted m d x) d m :=
  ⟨h.conjRight.conjLeft,h.conjRight.conjRight.conjLeft⟩
def back (h : Proof Δ (law m d x)) (f : Proof Δ (fixed x))
    (room : Rename.Room Δ (lifted m d x) d m) (z : Proof Δ (.eq (snd m) .zero)) :
    Proof Δ (.eq (Rename.Target.entry instantiateIndex (lifted m d x) d m) x) :=
  h.impElim (.conjIntro f (.conjIntro room.fits (.conjIntro room.cap z)))

def cases : Rules 12 where
  empty m d := by
    intro Γ _
    apply write
    have p : Proof (pre m d .zero :: Γ) (pre m d .zero) := .logical (.premise .zero)
    exact .impIntro (.absurd (.impElim (.succNotZero _)
      ((Internal.nodeEq _ _).symmEq.eqTrans (Elevate.readZero.symmEq.eqTrans p.conjLeft))))
  other m d x y h := by
    have e := Elevate.unknownRead (j := _) (Δ := _) (fun i lt => h i (by omega)) (pair x y)
    exact .impIntro (.absurd (.impElim (PRA.under _ (h 11 (by decide)))
      (NumberLift.head ((Proof.logical (.premise .zero)).conjLeft.symmEq.eqTrans (PRA.under _ e)))))
  known m d x y j lt := by
    intro Γ h
    apply write
    apply Proof.impIntro
    have p : Proof (pre m d (joinCode j x y) :: Γ) (pre m d (joinCode j x y)) := .logical (.premise .zero)
    have z := p.conjRight.conjRight.conjRight
    have room := space p
    have ih := PRA.under (pre m d (joinCode j x y)) h
    match j with
    | 0 =>
      exact (Rename.Sync.rewriteTarget instantiateIndex d m (Elevate.run0 x y _)).eqTrans
        ((atPair instantiateIndex 0 (by decide) _ _ _ _).eqTrans (joinMap 0 (undo x z) (undo y z)))
    | 1 =>
      exact (Rename.Sync.rewriteTarget instantiateIndex d m (Elevate.run1 x y _)).eqTrans
        ((atPair instantiateIndex 1 (by decide) _ _ _ _).eqTrans (joinMap 1 (undo x z) (undo y z)))
    | 2 =>
      exact (Rename.Sync.rewriteTarget instantiateIndex d m (Elevate.run2 x y _)).eqTrans
        ((atPair instantiateIndex 2 (by decide) _ _ _ _).eqTrans (joinMap 2 (undo x z) (undo y z)))
    | 3 =>
      exact (Rename.Sync.rewriteTarget instantiateIndex d m (Elevate.run3 (pair x y) _)).eqTrans
        ((atRoof instantiateIndex _ _ _).eqTrans (tagMap 3 (undo _ z)))
    | 4 =>
      exact (Rename.Sync.rewriteTarget instantiateIndex d m (Elevate.run4 (pair x y) _)).eqTrans
        ((atBank instantiateIndex _ _ _).eqTrans (tagMap 4 (undo _ z)))
    | 5 =>
      exact (Rename.Sync.rewriteTarget instantiateIndex d m (Elevate.run5 x y _)).eqTrans
        ((atRow instantiateIndex _ _ _ _).eqTrans (joinMap 5 (.refl _) (undo y z)))
    | 6 =>
      exact (Rename.Sync.rewriteTarget instantiateIndex d m (Elevate.run6 x y _)).eqTrans
        (atNumEq instantiateIndex _ _ _)
    | 7 =>
      exact (Rename.Sync.rewriteTarget instantiateIndex d m (Elevate.run7 x y _)).eqTrans
        (atLt instantiateIndex _ _ _)
    | 9 =>
      have f := NumberLift.parts ((Opening.both x y).symmEq.eqTrans p.conjLeft)
      have a := Elevate.run9 (Δ := pre m d (joinCode 9 x y) :: Γ) x y (.unary .succ (depth m d))
      have r := room.change a
      have l := read (spec.usePrior ih (WidthScan.less d (Translation.lhsLt (.numeral 9) x y)))
      have u := read (spec.usePrior ih (WidthScan.less d (Translation.rhsLt (.numeral 9) x y)))
      exact (Rename.Sync.rewriteTarget instantiateIndex d m a).eqTrans
        ((atJoin instantiateIndex _ _ _ _ r.fits).eqTrans (joinMap 9
          (back l f.conjLeft (r.below (leftSmaller _ _ _)) z)
          (back u f.conjRight (r.below (rightSmaller _ _ _)) z)))
    | 8 =>
      have f := NumberLift.body ((Opening.unary 8 (Consistency.form8 (pair x y))).symmEq.eqTrans p.conjLeft)
      have a := Elevate.run8 (Δ := pre m d (joinCode 8 x y) :: Γ) (pair x y) (.unary .succ (depth m d))
      have r := room.change a
      have u := read (spec.usePrior ih (WidthScan.less d (rightBound (.numeral 8) (pair x y))))
      refine (Rename.Sync.rewriteTarget instantiateIndex d m a).eqTrans
        ((atNeg instantiateIndex _ _ _ r.fits).eqTrans (tagMap 8 ?_))
      exact back u f (r.below (bodySmaller _ _)) z
    | 10 =>
      have f := NumberLift.body ((Opening.unary 10 (Consistency.form10 (pair x y))).symmEq.eqTrans p.conjLeft)
      have a := Elevate.run10 (Δ := pre m d (joinCode 10 x y) :: Γ) (pair x y) (.unary .succ (depth m d))
      have r := room.change a
      have u := read (spec.usePrior ih (down d (rightBound (.numeral 10) (pair x y))))
      refine (Rename.Sync.rewriteTarget instantiateIndex d m a).eqTrans
        ((atExists instantiateIndex _ _ _ r.fits).eqTrans (tagMap 10 ?_))
      have q := bodySmaller (Δ := pre m d (joinCode 10 x y) :: Γ) (.numeral 10)
        (Elevate.run (pair x y) (.unary .succ (.unary .succ (depth m d))))
      have e := mapThree RenameCode.rename (.refl (pair x y)) (mapOne .succ (r.deeper q)) (.refl .one)
      exact (Rename.Sync.rewriteTarget instantiateIndex _ _ e.symmEq).eqTrans
        (back u f ((r.bind q).change e.symmEq) z)
    | 11 =>
      have f := NumberLift.body ((Opening.unary 11 (Consistency.form11 (pair x y))).symmEq.eqTrans p.conjLeft)
      have a := Elevate.run11 (Δ := pre m d (joinCode 11 x y) :: Γ) (pair x y) (.unary .succ (depth m d))
      have r := room.change a
      have u := read (spec.usePrior ih (WidthScan.less d (rightBound (.numeral 11) (pair x y))))
      refine (Rename.Sync.rewriteTarget instantiateIndex d m a).eqTrans
        ((Elevate.small instantiateIndex _ _ _ r.fits).eqTrans (tagMap 11 ?_))
      exact back u f (r.below (bodySmaller _ _)) z
    | j+12 => exact False.elim (by omega)

def cancel (h : Proof Δ (NumberLift.fixed x)) :
    Proof Δ (.eq (TreeScan.Inst.result (Elevate.run x .one) .zero) x) := by
  let a := Elevate.run x .one
  let m := Rename.key a .zero
  have d := (mapTwo .sub (pairFields.left (Γ := Δ) a .zero) (.refl a)).eqTrans (diffSelf a)
  have e := mapThree RenameCode.rename (.refl x) (mapOne .succ d) (.refl .one)
  exact (Commute.launch instantiateIndex a .zero).eqTrans
    ((Rename.Sync.rewriteTarget instantiateIndex _ _ e.symmEq).eqTrans
      (back (global cases m a x) h ((Rename.initial _ _).change e.symmEq) (pairFields.right _ _)))

end Restore
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
