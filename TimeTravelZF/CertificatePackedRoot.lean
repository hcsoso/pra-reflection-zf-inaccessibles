
import TimeTravelZF.CertificatePackedStep
import TimeTravelZF.CertificateJournalService

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}


open Compiler (permitted)
open Compiler.Layout (localInputs)
open Uniform (hypotheses)
open PRA.Specialize (closed)


open Parameter (Slot)
open PathFold.Packed
open PathFold.Packed.Vector (single)
variable {Ξ : List (Formula 2)} [Rooted Ξ]

def fromRoot {A : Formula 2} (h : Proof hypotheses A) : Proof Ξ (A.subst ρ) :=
  (closed ρ (show Proof [] (.imp (Uniform.admissible (.var 0) (.var 1)) A)
    from .impIntro h)).impElim (by
      simp only [Uniform.admissible,Formula.subst,Term.subst_binary,Term.subst_one]
      exact Rooted.valid)

def rootedGood {s : Slot 2} (h : s.Good hypotheses) : (relocate s).Good Ξ := by
  intro i
  have q := fromRoot (Ξ := Ξ) (h i)
  simp only [symbolOk,Formula.subst,Term.subst_binary,numberSubst,Term.subst_one] at q
  exact q

def rootSlots : Fin 2 → Term 1 := Scan.slots (head (.var 0)) (rest (.var 0))

theorem atRootSlots : (fun i => (rootSlots i).subst (single (.var (n := 2) 0))) = ρ := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i <;>
    simp only [rootSlots,ρ,Scan.slots,Fin.cases_zero,Fin.cases_succ,rootWidth,source,
      head,rest,Term.subst_unary,Term.subst,single] <;> rfl

theorem atRootFrame (s : Slot 2) :
    Rename.slot (single (.var (n := 2) 0)) (Rename.slot rootSlots s) = relocate s := by
  rw [Rename.compose,atRootSlots]
  rfl

theorem rootTerm (f : Term 2) :
    (f.subst rootSlots).subst (single (.var (n := 2) 0)) = f.subst ρ := by
  rw [PRA.Specialize.termComp,atRootSlots]

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
