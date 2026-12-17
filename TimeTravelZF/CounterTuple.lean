import TimeTravelZF.CounterSegment
import TimeTravelZF.TuplePiOne

set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Counter PiOne

variable {n k : Nat} {δ : Signed.Formula} {a l t p : Term n}

/-- The script is executed above a pending stack. The number of
steps is independent of any surplus fuel in the original proof. -/
structure LeftRun (Δ : List (Formula n)) (a p l t : Term n) where
  length : Proof Δ (Aux.Replay.Numeric.Internal.lower l t)
  returns : Proof Δ (.eq (.binary (scriptRun rules) t (entering l a p))
    (firstState p (denied a)))

def LeftRun.finish {Δ : List (Formula n)} (u : LeftRun Δ a p l t)
    (h : Proof Δ (.eq (.binary checkZF p a) .one)) :
    Proof Δ (replayData.passes (Counter.join a l p)) :=
  joinAccepted h u.length u.returns

def LeftRun.under {Δ : List (Formula n)} (u : LeftRun Δ a p l t) (A : Formula n) :
    LeftRun (A :: Δ) a p l t :=
  ⟨PRA.under A u.length, PRA.under A u.returns⟩

def tupleTarget (k : Nat) (δ : Signed.Formula) : Term (k+2) :=
  let xs := (Reflection.variables k).foldl
    (fun b x => Term.binary .nodeCode x b) .zero
  (Term.binary .conclusionAt (.numeral (universal δ).code) xs).rename Fin.succ

def assumptions (k : Nat) (δ : Signed.Formula) :=
  [failureAt k δ, (Reflection.premiseAt k (universal δ)).weaken]

def checkTuple (k : Nat) (δ : Signed.Formula) :
    Proof (assumptions k δ) (.eq (.binary checkZF (.var 1) (tupleTarget k δ)) .one) := by
  have h : Proof (assumptions k δ) (Reflection.premiseAt k (universal δ)).weaken :=
    .logical (.premise (.succ .zero))
  simp only [Reflection.premiseAt,Formula.weaken,Formula.rename,Term.rename_binary,
    Term.rename_one,Term.rename] at h
  simp only [tupleTarget, Term.rename_binary]
  exact h

def tupleCertificate {l t : Term (k+2)}
    (u : LeftRun (assumptions k δ) (tupleTarget k δ) (.var 1) l t) :
    TupleCertificate replayData k δ (Counter.join (tupleTarget k δ) l (.var 1)) :=
  u.finish (checkTuple k δ)

def fromSegment {l t : Term (k+2)}
    (u : Proof (assumptions k δ)
      (segment l .zero (TreeScan.push (tupleTarget k δ) .zero)
        (pending (.var 1) (tupleTarget k δ)) t)) :
    TupleCertificate replayData k δ (Counter.join (tupleTarget k δ) l (.var 1)) :=
  tupleCertificate (t := t) ⟨.conjLeft u, .conjRight u⟩

noncomputable def reflectLeft {l t : Term (k+2)}
    (u : LeftRun (assumptions k δ) (tupleTarget k δ) (.var 1) l t) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (universal δ)) :=
  reflectTuple (tupleCertificate u)

end TimeTravelZF.ZFReduction
