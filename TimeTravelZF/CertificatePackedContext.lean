import TimeTravelZF.CertificatePackedProfile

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

def args (v : Fin 23 → Term n) (i : Fin 17) :=
  if h : i.val < 10 then
    if h' : i.val < 8 then bank v ⟨i.val,h'⟩
    else if i.val = 8 then value (v 1) else target (descend (v 5))
  else tail v ⟨i.val-10,by omega⟩

def page (x : Term n) := Pattern.expr (Fin.cases x Fin.elim0) (fuel (.var 0))
def pay (v : Fin 23 → Term n) := bound (page (bank v 3)) (grade (value (v 1)))
def assertion (v : Fin 23 → Term n) :=
  ClaimCode.Path.ArithmeticRead.Logic.Machine.truth (v 1) (v 6)
def matching (v : Fin 23 → Term n) := linksAt (numbers (bank v 7)) (v 6) (v 7)
def controlAt (v : Fin 23 → Term n) := P.interpret P.control (v 0) (args v)

def context (v : Fin 23 → Term n) :=
  cons (P.controlAt v) (cons (matching v) (cons (assertion v) (cons (pay v) (v 3))))

theorem subValue (x : Term n) : (value x).subst ρ = value (x.subst ρ) := by
  simp only [SourceProgram.value,appCode,substCons,substNum,Term.subst_unary,Term.subst_one,Term.subst_zero]

theorem subArgs (v : Fin 23 → Term n) :
    (fun i => (args v i).subst ρ) = args (fun i => (v i).subst ρ) := by
  funext i
  unfold args
  split
  · split
    · rfl
    split
    · exact subValue ρ _
    · simp only [SourceProgram.Checked.AllowanceRead.target,descend,Term.subst_unary]
  · rfl

theorem subPage (x : Term n) : (page x).subst ρ = page (x.subst ρ) := by
  unfold page
  rw [substExpr]
  apply congrArg (fun u => Pattern.expr u (fuel (.var 0)))
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem subPay (v : Fin 23 → Term n) :
    (pay v).subst ρ = pay (fun i => (v i).subst ρ) := by
  simp only [pay,bound,equals,Translation.bin,grade,ClaimCode.Path.unary,subValue,subPage,
    appCode,substCons,substNum,Term.subst_zero,Term.subst_one,bank]

theorem subMatching (v : Fin 23 → Term n) :
    (matching v).subst ρ = matching (fun i => (v i).subst ρ) := by
  simp only [matching,numbers,linksAt,ClaimCode.Path.unary,appCode,substCons,substNum,
    Term.subst_ternary,Term.subst_zero,Term.subst_one,bank]

theorem subAssertion (v : Fin 23 → Term n) :
    (assertion v).subst ρ = assertion (fun i => (v i).subst ρ) := by
  simp only [assertion,ClaimCode.Path.ArithmeticRead.Logic.Machine.truth,instanceOf,
    Term.subst_binary,Term.subst_unary]

theorem subControl (v : Fin 23 → Term n) :
    (P.controlAt v).subst ρ = P.controlAt (fun i => (v i).subst ρ) := by
  rw [controlAt,controlAt,subInterpret,subArgs]

theorem subContext (v : Fin 23 → Term n) :
    (P.context v).subst ρ = P.context (fun i => (v i).subst ρ) := by
  simp only [context,substCons,subControl,subMatching,subAssertion,subPay]

end Profile
end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename