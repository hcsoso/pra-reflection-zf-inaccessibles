import TimeTravelZF.CertificatePolicyArithmetic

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

open Inaccessible.Induction.Transfer.Funded
open Travel.Funding (depth demand required)
open Theory.Compile (asserted)
open Script.Scan Launch
variable {M : Model} {p data : Term n}

def packedPrice (M : Model) (k : Nat) (p : Term n) :
    ArithmeticRow Δ (.eq (.unary (Packed.fuel M k) p) (Packed.price M k p)) := by
  have e := ArithmeticRow.evalUnary (Δ := Δ) (Fin.cases p Fin.elim0) (Packed.price M k (.var 0))
  simp only [Packed.price,Model.extra,reserve,Packed.tree,Ordinary.budget,Ordinary.bump,Ordinary.twice,
    depth,demand,Placement.summary,fst,snd,required,asserted,ClosedUse.form,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst,Term.subst] at e
  exact e

def sourcePrice (M : Model) (k : Nat) (p : Term n) :
    ArithmeticRow Δ (.eq (.unary (M.fuel k) p) (M.price k p)) := by
  have e := ArithmeticRow.evalUnary (Δ := Δ) (Fin.cases p Fin.elim0) (M.price k (.var 0))
  simp only [Model.price,Model.extra,reserve,Model.tree,Ordinary.budget,Ordinary.bump,Ordinary.twice,
    depth,demand,Placement.summary,fst,snd,required,asserted,ClosedUse.form,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst,Term.subst] at e
  exact e

def priceRule (M : Model) (k : Nat) (p data : Term n) :
    ArithmeticRow Δ (.imp (.eq (Packed.tree M k (Travel.pair p data)) (M.tree k p))
      (.eq (.unary (Packed.fuel M k) (Travel.pair p data)) (.unary (M.fuel k) p))) := by
  let A := Formula.eq (Packed.tree M k (Travel.pair p data)) (M.tree k p)
  have e : ArithmeticRow (A :: Δ) A := .logical (.premise .zero)
  refine .impIntro ((packedPrice M k _).eqTrans (ArithmeticRow.eqTrans ?_ (sourcePrice M k p).symmEq))
  unfold Packed.price Model.price Model.extra reserve Ordinary.budget Ordinary.bump Ordinary.twice
    depth demand Placement.summary fst snd
  repeat first | exact e | exact ArithmeticRow.refl _ | apply ArithmeticRow.unary | apply ArithmeticRow.binary

def recoverTree (room : SeedRoom k slot) (M : Model) (p data : Term n) :
    Procedure slot Δ (.eq (Packed.tree M k (Travel.pair p data)) (M.tree k p)) :=
  .chainEq room.wide
    (.first room.fields (.small room.wide (.refl (Travel.pair p data))))
    (.small room.wide (ArithmeticRow.project (Fin.cases p Fin.elim0) 0).symmEq)

def recoverFuel (room : SeedRoom k slot) (M : Model) (p data : Term n) :
    Procedure slot Δ (.eq (.unary (Packed.fuel M k) (Travel.pair p data)) (.unary (M.fuel k) p)) :=
  .impElim (.small room.wide (priceRule M k p data)) (recoverTree room M p data)

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
