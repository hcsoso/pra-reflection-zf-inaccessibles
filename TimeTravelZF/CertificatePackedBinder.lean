import TimeTravelZF.CertificatePackedCalls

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

theorem subBody (a y : Term n) : (body a y).subst ρ = body (a.subst ρ) (y.subst ρ) := by
  simp only [body,Walk.Action.form,Walk.Action.formulaMode,Walk.value,TupleSyntax.translated,
    Term.subst_binary,Term.subst_ternary,Term.subst_one]

theorem subBinderBase (v : Fin 23 → Term n) (a : Term n) :
    (P.binderBase v a).subst ρ = P.binderBase (fun j => (v j).subst ρ) (a.subst ρ) := by
  simp only [binderBase,insideCtx,existsCode,substCons,substNum,subBody,subControl,subMatching,
    subContext,outerCtx,Term.subst_unary,bound,equals,Translation.bin,grade,ClaimCode.Path.unary,
    subPage,subValue,bank,appCode,Term.subst_one,Term.subst_zero]

theorem subTuple (y : Term n) : (localTuple y).subst ρ = localTuple (y.subst ρ) := by
  simp only [localTuple,ClaimCode.Path.packed,SourceProgram.Checked.combine,appCode,substCons,substNum,
    subFresh,up,Term.subst_one,Term.subst_zero,Term.subst_binary]

theorem subFrame (f x : Term n) :
    (ClaimCode.Matching.extend f x).subst ρ =
      ClaimCode.Matching.extend (f.subst ρ) (x.subst ρ) := by
  simp only [ClaimCode.Matching.extend,TupleSyntax.bin,appCode,substCons,substNum,
    Term.subst_one,Term.subst_zero]

theorem subBinder (v : Fin 23 → Term n) (a : Term n) :
    (P.binder v a).subst ρ = P.binder (fun j => (v j).subst ρ) (a.subst ρ) := by
  simp only [binder,subPack,subLayout,subBinderBase,subTuple,subReset,subRenew,subFrame,
    bank,tail,descend,up,subFresh,Term.subst_binary,Term.subst_unary,Term.subst_zero]

end Profile
end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename