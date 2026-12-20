import TimeTravelZF.CertificateSessionCutTrace

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace Entries
open Inputs.Archive.Entries renaming valid → entryValid, step → entryStep, allAt → every
open Arithmetic.Certificate.Parameter.Gates (choose branchCheck tests)
variable {q r₀ t : Program 2} {x y i : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Script.Scan TreeScan.Library Inputs Inputs.Archive.Links
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen (guardedBy addressOf late original filterCode filteredAt requirement)
open Arithmetic.Certificate.Parameter.Gates (reflect relates)
variable {M : Model} {scanner : Program 3}
open Frozen (sourceArgs)
variable {p : Term n}


def snocFacts (g z i : Term n) :=
  Formula.conj (.eq (size (Travel.snoc g z)) (.unary .succ (size g)))
    (.conj (Travel.slot (Travel.snoc g z) (size g) z)
      (.imp (Inputs.inRange g i) (.conj (Internal.lower (size g) i)
        (Travel.slot (Travel.snoc g z) i (readAt g i)))))

def snocProof (g z i : Term n) : Proof [] (snocFacts g z i) :=
  .conjIntro (Travel.Birth.length _ _) (.conjIntro (Travel.Birth.last _ _)
    (.impIntro (.conjIntro (withinPrev assumeEq) (Travel.Birth.keep z (Inputs.available assumeEq)))))

def snocSchema : Formula 3 := snocFacts (.var 0) (.var 1) (.var 2)

def facts (gt : 3 < slot.arity) (g z i : Term n) : Procedure slot Δ (snocFacts g z i) := by
  let σ : Fin 3 → Term n := Fin.cases g (Fin.cases z (Fin.cases i Fin.elim0))
  have b : Slot.formulaPeak snocSchema < 4 := by decide
  have h : Procedure slot Δ (snocSchema.subst σ) :=
    .fixed σ (snocProof _ _ _) (Nat.lt_of_lt_of_le b gt)
  simp only [snocSchema,snocFacts,Travel.slot,Inputs.inRange,Internal.lower,readAt,size,
    Travel.snoc,TreeScan.push,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at h
  exact h

def keepPrefix (q : Program 2) (g z x i : Term n) :=
  Formula.imp (Internal.lower (size g) i)
    (.imp (Inputs.passes (entryStep q) i (Travel.pair g x))
      (Inputs.passes (entryStep q) i (Travel.pair (Travel.snoc g z) x)))

def keepStep (room : SeedRoom k slot) (q : Program 2) (g z x i : Term n) :
    Procedure slot Δ (.imp (keepPrefix q g z x i) (keepPrefix q g z x (.unary .succ i))) := by
  let P := Inputs.passes (entryStep q) (.unary .succ i) (Travel.pair g x)
  let Γ := P :: Inputs.inRange g i :: keepPrefix q g z x i :: Δ
  have gt := room.wide
  have old : Procedure slot Γ P := .logical (.premise .zero)
  have f := (facts (Δ := Γ) gt g z i).conjRight.conjRight.impElim (.logical (.premise (.succ .zero)))
  have same := Variable.getAt gt _ _ _ f.conjRight
  refine .impIntro (.impIntro (.impIntro (append gt ?_ ?_)))
  · exact .impElim (.impElim (.logical (.premise (.succ (.succ .zero)))) f.conjLeft)
      (tests gt old).conjLeft
  · exact .chainEq gt (eval room q _ x i) (.chainEq gt
      (.binary gt q same (.small gt (.refl x))) (previous room q g x i old))

def extendLog (room : SeedRoom k slot) (q : Program 2) (g z x : Term n)
    (old : Procedure slot Δ (every q g x)) (last : Procedure slot Δ (entryValid q x z)) :
    Procedure slot Δ (every q (Travel.snoc g z) x) := by
  let A := keepPrefix q (rise g) (rise z) (rise x) (.var 0)
  have h : Procedure slot Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,keepPrefix,Internal.lower,size,Inputs.passes,Inputs.bad,Travel.pair,
        Travel.snoc,TreeScan.push,Formula.instantiate,Formula.subst,Term.subst_unary,
        Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.small room.wide (emptyPass _ _)))
    · simp only [A,keepPrefix,Internal.lower,size,Inputs.passes,Inputs.bad,Travel.pair,
        Travel.snoc,TreeScan.push,atSuccessor,Formula.subst,Term.subst_unary,
        Term.subst_binary,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact keepStep room q (rise g) (rise z) (rise x) (.var 0)
  have r := Procedure.allElim (size g) h
  simp only [A,keepPrefix,Internal.lower,size,Inputs.passes,Inputs.bad,Travel.pair,
    Travel.snoc,TreeScan.push,Formula.instantiate,Formula.subst,Term.subst_unary,
    Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] at r
  have gt := room.wide
  have f := facts (Δ := Δ) gt g z .zero
  have hit := Variable.getAt gt _ _ _ f.conjRight.conjLeft
  exact .chainEq gt (.binary gt (Inputs.check (entryStep q)) f.conjLeft (.small gt (.refl _)))
    (append gt ((r.impElim (Service.reflexive gt (size g))).impElim old)
      (.chainEq gt (eval room q _ x _) (.chainEq gt (.binary gt q hit (.small gt (.refl x))) last)))

end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded