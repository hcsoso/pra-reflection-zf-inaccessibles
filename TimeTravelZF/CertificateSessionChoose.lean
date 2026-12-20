import TimeTravelZF.CertificateSessionRouteTrial

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace TagChoice

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → chooseCommand, tagged → taggedWord, testTag → compareTag
open TreeScan.Travel.Agreement
open TreeScan.Travel.Agreement.ProofTree
variable {i v x y : Term n}


def comparison (j a : Nat) (i v g x : Term n) :=
  Term.ternary (compareTag a) i (Travel.pair v (taggedWord j x)) g

def compareProof (j a : Nat) (i v g x : Term n) :
    Proof Δ (.eq (comparison j a i v g x) (Commute.delta (.numeral (j+1)) (.numeral a))) := by
  let σ := triple i (Travel.pair v (taggedWord j x)) g
  have test := Inputs.Test.termEq (Δ := Δ) σ (Commute.delta (fst (snd (.var 1))) (.numeral a))
  simp only [Commute.delta,fst,snd,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst] at test
  have eq : Proof Δ (.eq (fst (snd (Travel.pair v (taggedWord j x)))) (.numeral (j+1))) :=
    (mapOne .leftCode (pairFields.right v (taggedWord j x))).eqTrans (pairFields.left _ _)
  exact test.eqTrans (mapTwo .add (mapTwo .sub eq (.refl _)) (mapTwo .sub (.refl _) eq))

def pickLaw (j a : Nat) (i v g x y z : Term n) :=
  Formula.eq (.ternary .ifZero (comparison j a i v g x) y z) (if j+1 = a then y else z)

def law (j a : Nat) (i v g x y z : Term n) : Proof [] (pickLaw j a i v g x y z) := by
  have e := mapThree (Δ := []) .ifZero (compareProof j a i v g x) (.refl y) (.refl z)
  unfold pickLaw
  split
  · rename_i h
    subst a
    exact e.eqTrans (Path.yes (.refl _) _ _)
  · rename_i h
    exact e.eqTrans (Path.no (Anchor.distinct _ _ h) _ _)

def schema (j a : Nat) : Formula 6 :=
  pickLaw j a (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def applySwitch {j a : Nat} (gt : 3 < slot.arity) (short : Slot.formulaPeak (schema j a) < 4)
    (yes no : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord j x)
    Procedure slot Δ (.eq (.ternary (chooseCommand a yes no) i w g)
      (if j+1 = a then .ternary yes i w g else .ternary no i w g)) := by
  let w := Travel.pair v (taggedWord j x)
  let args := triple i w g
  let y := Term.ternary yes i w g
  let z := Term.ternary no i w g
  let σ : Fin 6 → Term n := Fin.cases i (Fin.cases v (Fin.cases g (triple x y z)))
  have r : Procedure slot Δ ((schema j a).subst σ) :=
    .fixed σ (law j a _ _ _ _ _ _) (Nat.lt_of_lt_of_le short gt)
  have first : ArithmeticRow Δ (.eq (.ternary (chooseCommand a yes no) i w g)
      (.ternary .ifZero (comparison j a i v g x) y z)) :=
    .ternaryApp (σ := args) (p := compareTag a) (u := yes) (v := no) .ifZero (.refl _) (.refl _) (.refl _)
  unfold schema pickLaw at r
  by_cases h : j+1 = a <;> simp only [h, ↓reduceIte] <;>
    simp only [h, ↓reduceIte, comparison,taggedWord,Travel.pair,Formula.subst,Term.subst_ternary,
      Term.subst_binary,Term.subst_unary,numberSubst,Term.subst] at r <;>
    exact .chainEq gt (.small gt first) r

end TagChoice
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
