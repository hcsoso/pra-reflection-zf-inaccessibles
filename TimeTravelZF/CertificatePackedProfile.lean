import TimeTravelZF.CertificatePackedOperation

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots substCons substNum substArgs substExpr replace substExtend)
open Parameter (Slot recursion)
open ClaimCode.Path.ArithmeticRead (direct)
variable {n m j d : Nat} (ρ : Fin n → Term d)
set_option maxHeartbeats 2000000


/-- The symbols and the guard depend only on the immutable root pair. -/
structure Profile where
  symbols : Slot 1
  guard : Term 1
  packet : Op 21
  control : Op 17

namespace Profile
variable (P : Profile)
open AnswerCode (rest answers)
open ClaimCode (generator)

def atRoot (x : Term n) := slot (Vector.single x) P.symbols
def prior (x : Term n) := P.guard.subst (Vector.single x)
def table (x : Term n) := Term.unary (answers generator) (rest x)

theorem singleton (x : Term n) :
    (fun i => (Vector.single x i).subst ρ) = Vector.single (x.subst ρ) := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem subSymbols (x : Term n) :
    slot ρ (P.atRoot x) = P.atRoot (x.subst ρ) := by
  rw [atRoot,atRoot,compose,singleton]

theorem subGuard (x : Term n) : (P.prior x).subst ρ = P.prior (x.subst ρ) := by
  rw [prior,prior,PRA.Specialize.termComp,singleton]

theorem subTable (x : Term n) : (table x).subst ρ = table (x.subst ρ) := by
  simp only [table,rest,Term.subst_unary]

def interpret (A : Op m) (x : Term n) (v : Fin m → Term n) :=
  A.run (P.atRoot x) (P.prior x) (table x) v

theorem subInterpret (A : Op m) (x : Term n) (v : Fin m → Term n) :
    (P.interpret A x v).subst ρ = P.interpret A (x.subst ρ) (fun i => (v i).subst ρ) := by
  rw [interpret,interpret,Op.subRun,subSymbols,subGuard,subTable]

end Profile
end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename