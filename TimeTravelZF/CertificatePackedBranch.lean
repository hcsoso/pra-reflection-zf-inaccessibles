import TimeTravelZF.CertificatePackedBinder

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

open ClaimCode.Path.ArithmeticRead.Logic.Atomic (hd tl lhsAt rhsAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine (onTag thirdCase fourthCase)
open PathFold.Packed.Vector (Equal)
open TreeScan.Travel (fst snd)
open TreeScan.Travel.Inputs.Test (termEq)
variable {x i a b j₀ : Term n} {v : Fin 23 → Term n}

def ports (v : Fin 23 → Term n) (i j a b t : Term n) : Fin 28 → Term n :=
  Fin.cases i (Fin.cases j (Fin.cases a (Fin.cases b (Fin.cases t v))))

def raw (i x : Term n) :=
  let v := Vector.read x 23
  ports v i (hd (v 1)) (lhsAt (v 1)) (rhsAt (v 1)) (tl (v 1))

def choose (v : Fin 23 → Term n) (i j a b t : Term n) :=
  onTag j .zero .zero (.ternary .ifZero i (P.left v a) (P.right v a b)) (P.binder v t)

def schema := P.choose (fun j => .var j.succ.succ.succ.succ.succ)
  (.var (n := 28) 0) (.var 1) (.var 2) (.var 3) (.var 4)

def branch := TreeScan.Travel.Inputs.Test.term
  (P.schema.subst (raw (.var (n := 2) 0) (.var 1)))

theorem subPorts (v : Fin 23 → Term n) (i j a b t : Term n) :
    (fun k => (ports v i j a b t k).subst ρ) =
      ports (fun k => (v k).subst ρ) (i.subst ρ) (j.subst ρ) (a.subst ρ) (b.subst ρ) (t.subst ρ) := by
  funext k
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))) k

theorem subRaw (i x : Term n) :
    (fun j => (raw i x j).subst ρ) = raw (i.subst ρ) (x.subst ρ) := by
  unfold raw
  dsimp only
  rw [subPorts]
  have e := Vector.subRead x ρ 23
  have f := congrFun e 1
  simp only [e,lhsAt,rhsAt,tl,hd,fst,snd,Term.subst_unary,f]

theorem subChoose (v : Fin 23 → Term n) (i j a b t : Term n) :
    (P.choose v i j a b t).subst ρ =
      P.choose (fun k => (v k).subst ρ) (i.subst ρ) (j.subst ρ) (a.subst ρ) (b.subst ρ) (t.subst ρ) := by
  simp only [choose,onTag,Term.subst_ternary,Term.subst_unary,Term.subst_zero,subLeft,subRight,subBinder]

theorem specialize (v : Fin 23 → Term n) (i j a b t : Term n) :
    P.schema.subst (ports v i j a b t) = P.choose v i j a b t := by
  rw [schema,subChoose]
  rfl

def branchEq (i x : Term n) :
    Proof Δ (.eq (.binary P.branch i x) (P.schema.subst (raw i x))) := by
  have h := termEq (Δ := Δ) (Scan.slots i x) (P.schema.subst (raw (.var 0) (.var 1)))
  rw [PRA.Specialize.termComp,subRaw] at h
  exact h

end Profile
end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename