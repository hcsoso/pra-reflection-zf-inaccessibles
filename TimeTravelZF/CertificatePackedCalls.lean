import TimeTravelZF.CertificatePackedLift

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

def left (v : Fin 23 → Term n) (a : Term n) :=
  pack (layout (v 0) a (v 2) (P.context v) (v 4) (descend (v 5)) (v 6) (v 7) (bank v) (tail v))

def binderBase (v : Fin 23 → Term n) (a : Term n) :=
  insideCtx (cons (existsCode (body a (v 6))) (cons (P.controlAt v) (cons (matching v)
    (cons (bound (page (bank v 3)) (grade (value a))) (P.context v))))) a (v 6)

def binder (v : Fin 23 → Term n) (a : Term n) :=
  let t := tail v
  let u := bank v
  pack (layout (v 0) a (.unary .succ (v 2)) (P.binderBase v a) (up (v 4))
    (descend (v 5)) (localTuple (v 6)) (.unary .succ (v 7))
    (reset (fun i => up (u i)) (up (u 6)) (ClaimCode.Matching.extend (up (u 7)) fresh))
    (renew (fun i => up (t i)) (up (t 5))))

def firstData (v : Fin 23 → Term n) (a : Term n) :=
  let u := layout (v 0) a (v 2) (P.context v) (v 4) (descend (v 5)) (v 6) (v 7) (bank v) (tail v)
  P.interpret P.packet (v 0) (fourArgs (args u))

def rightBase (v : Fin 23 → Term n) (a : Term n) :=
  cons (P.firstData v a) (cons (fourGoal (P.controlAt v))
    (fourTail (cons (matching v) (cons (assertion v) (cons (pay v) (P.context v))))))

def right (v : Fin 23 → Term n) (a b : Term n) :=
  pack (layout (v 0) b (fourWidth (v 2)) (P.rightBase v a) (raise4 (v 4))
    (.binary .add (descend (v 5)) (extent a)) (raise4 (v 6)) (v 7)
    (reset (liftAll (bank v)) (up (up (up fresh))) (raise4 (bank v 7)))
    (renew (liftAll (tail v)) (up (up fresh))))

theorem subLeft (v : Fin 23 → Term n) (a : Term n) :
    (P.left v a).subst ρ = P.left (fun j => (v j).subst ρ) (a.subst ρ) := by
  simp only [left,subPack,subLayout,subContext,descend,Term.subst_unary,bank,tail]
  rfl

theorem subFirstData (v : Fin 23 → Term n) (a : Term n) :
    (P.firstData v a).subst ρ = P.firstData (fun j => (v j).subst ρ) (a.subst ρ) := by
  simp only [firstData,subInterpret,subFour,subArgs,subLayout,subContext,descend,Term.subst_unary,bank,tail]
  rfl

theorem subRightBase (v : Fin 23 → Term n) (a : Term n) :
    (P.rightBase v a).subst ρ = P.rightBase (fun j => (v j).subst ρ) (a.subst ρ) := by
  simp only [rightBase,substCons,subFirstData,subControl,subMatching,subAssertion,subPay,
    subContext,fourGoal,fourTail,raisedGoal,outerCtx,Term.subst_binary,Term.subst_unary,Term.subst_zero]

theorem subRight (v : Fin 23 → Term n) (a b : Term n) :
    (P.right v a b).subst ρ = P.right (fun j => (v j).subst ρ) (a.subst ρ) (b.subst ρ) := by
  simp only [right,subPack,subLayout,subRightBase,subReset,subRenew,subLift,bank,tail,descend,
    extent,AnswerCode.Route.Plan.sizeOfList,AnswerCode.Route.Plan.catalogue,fourWidth,
    raise4,up,subFresh,Term.subst_binary,Term.subst_unary,Term.subst_zero]
  rfl

end Profile
end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename