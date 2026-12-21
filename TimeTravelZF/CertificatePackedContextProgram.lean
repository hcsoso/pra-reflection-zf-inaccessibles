import TimeTravelZF.CertificatePackedContext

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

open PathFold.Packed.Vector (read pack Equal programFor project recover)
variable {Δ : List (Formula n)} {v : Fin 23 → Term n} {x : Term n}

def contextTerm := P.context (Term.var (n := 23))
def contextProgram := programFor P.contextTerm
def widthProgram := programFor (.var (n := 23) 2)

theorem contextSub (v : Fin 23 → Term n) : P.contextTerm.subst v = P.context v := by
  unfold contextTerm
  rw [subContext]
  rfl

def contextAt (e : Equal Δ (Vector.read x 23) v) :
    Proof Δ (.eq (.unary P.contextProgram x) (P.context v)) := by
  have h := (Vector.project P.contextTerm x).eqTrans (e.term P.contextTerm)
  rw [contextSub] at h
  exact h

def widthAt (e : Equal Δ (Vector.read x 23) v) :
    Proof Δ (.eq (.unary widthProgram x) (v 2)) :=
  (Vector.project (.var 2) x).eqTrans (e 2)

def contextAtPack (v : Fin 23 → Term n) :
    Proof Δ (.eq (.unary P.contextProgram (pack v)) (P.context v)) :=
  P.contextAt (Vector.unpack v)

def widthAtPack (v : Fin 23 → Term n) :
    Proof Δ (.eq (.unary widthProgram (pack v)) (v 2)) := widthAt (Vector.unpack v)

end Profile
end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename