import TimeTravelZF.CertificatePackedUnpack

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots substCons substNum substArgs substExpr replace substExtend)
open Parameter (Slot recursion)
open ClaimCode.Path.ArithmeticRead (direct)
variable {n m j d : Nat} (ρ : Fin n → Term d)
set_option maxHeartbeats 2000000


namespace Profile
variable (P : Profile)
open AnswerCode.Route.Enumeration (descend)
open SourceProgram (value)
open SourceProgram.Checked.AllowanceRead (target)
open SourceProgram.Checked.NumeralOrder (bound)
open SourceProgram.Checked.RankRead (grade)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
open ClaimCode.Matching (numbers linksAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine (truth)
open PathFold.Packed.Vector (bank tail)

open ClaimCode.Path.ArithmeticRead.Logic.Machine (body)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (insideCtx up localTuple)
open AnswerCode.Route.Enumeration (extent)
open Maximal (existsCode)
open PathFold.Packed.Vector (layout pack subPack)
open Template.Bundle (fourArgs fourTail fourGoal fourWidth)
open Recover (fresh)
variable {Δ : List (Formula n)}

def raise4 (x : Term n) := up (up (up (up x)))

def reset (v : Fin 8 → Term n) (l f : Term n) (j : Fin 8) :=
  if j = 6 then l else if j = 7 then f else v j

def renew (v : Fin 7 → Term n) (q : Term n) (j : Fin 7) :=
  if j = 5 then q else v j

def liftAll (v : Fin m → Term n) (j : Fin m) := raise4 (v j)

theorem subLayout (root a w g input pos y i : Term n) (v : Fin 8 → Term n) (t : Fin 7 → Term n) :
    (fun j => (layout root a w g input pos y i v t j).subst ρ) =
      layout (root.subst ρ) (a.subst ρ) (w.subst ρ) (g.subst ρ) (input.subst ρ)
        (pos.subst ρ) (y.subst ρ) (i.subst ρ) (fun j => (v j).subst ρ) (fun j => (t j).subst ρ) := by
  funext j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  simp only [layout,Fin.cases_succ]
  split <;> rfl

theorem subReset (v : Fin 8 → Term n) (l f : Term n) :
    (fun j => (reset v l f j).subst ρ) =
      reset (fun j => (v j).subst ρ) (l.subst ρ) (f.subst ρ) := by
  funext j
  unfold reset
  split <;> first | rfl | split <;> rfl

theorem subRenew (v : Fin 7 → Term n) (q : Term n) :
    (fun j => (renew v q j).subst ρ) =
      renew (fun j => (v j).subst ρ) (q.subst ρ) := by
  funext j
  unfold renew
  split <;> rfl

theorem subLift (v : Fin m → Term n) :
    (fun j => (liftAll v j).subst ρ) = liftAll (fun j => (v j).subst ρ) := by
  funext j
  simp only [liftAll,raise4,up,Term.subst_binary,Term.subst_zero]

theorem subFresh : (fresh : Term n).subst ρ = fresh := by
  simp only [fresh,substCons,Term.subst_zero]

theorem subFour (v : Fin m → Term n) :
    (fun j => (fourArgs v j).subst ρ) = fourArgs (fun j => (v j).subst ρ) := by
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)))) j <;>
    simp only [fourArgs,Template.Bundle.nextArgs,Template.Bundle.front,Template.Bundle.shifted,
      Fin.cases_succ,Fin.cases_zero,up,subFresh,Term.subst_binary,Term.subst_zero]

end Profile
end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename