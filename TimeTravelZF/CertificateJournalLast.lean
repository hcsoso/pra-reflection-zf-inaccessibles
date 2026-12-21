
import TimeTravelZF.CertificateJournalAdvance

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


open Inaccessible.Induction.Stored
open Arithmetic.Certificate.Uniform.Fields (lookupStored)
open Arithmetic.Certificate.Parameter.Gates (split)
open TreeScan.Travel.Agreement.ProofTree.Depth
namespace Register
variable {P : Formula 1} {x y : Term n} {A B R : Formula n}

def lastLaw (g a x : Term n) :=
  Formula.imp (Travel.mem (Travel.snoc g a) x) (.imp (Travel.mem g x).neg (.eq a x))

def lastProof (g a x : Term n) : Proof [] (lastLaw g a x) := by
  refine .impIntro (.impIntro ?_)
  exact Color.Picture.splitLast (.logical (.premise (.succ .zero)))
    (.absurd (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
    (.logical (.premise .zero))

def splitTail (gt : 3 < slot.arity) (g a x : Term n) : Procedure slot Δ (lastLaw g a x) := by
  let σ : Fin 3 → Term n := Fin.cases g (Fin.cases a (Fin.cases x Fin.elim0))
  let C := lastLaw (.var (n := 3) 0) (.var 1) (.var 2)
  have b : Slot.formulaPeak C < 4 := by decide
  have h : Procedure slot Δ (C.subst σ) :=
    .fixed σ (lastProof _ _ _) (Nat.lt_of_lt_of_le b gt)
  simp only [C,lastLaw,Travel.mem,Travel.snoc,TreeScan.push,Formula.neg,Formula.subst,
    Term.subst_binary,Term.subst_one,Term.subst_zero,Term.subst] at h
  exact h

def either (gt : 3 < slot.arity) (cases : Procedure slot Δ (.imp A.neg B))
    (l : Procedure slot (A :: Δ) R) (r : Procedure slot (B :: Δ) R) : Procedure slot Δ R := by
  let Γ := Formula.imp B R :: Formula.imp A R :: Formula.imp A.neg B :: Δ
  have law : ArithmeticRow Γ R := by
    refine Arithmetic.Certificate.Parameter.Gates.split A ?_ ?_
    · exact .impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero))
    · exact .impElim (.logical (.premise (.succ .zero)))
        (.impElim (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise .zero)))
  exact .impElim (.impElim (.impElim (.small gt (.impIntro (.impIntro (.impIntro law))))
    cases) (.impIntro l)) (.impIntro r)

def reuse (gt : 3 < slot.arity) (e : Procedure slot Δ (.eq x y))
    (h : Procedure slot Δ (Inaccessible.Induction.Stored.check P x)) :
    Procedure slot Δ (Inaccessible.Induction.Stored.check P y) :=
  Procedure.transport P gt (fun _ => e) h

end Register
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
