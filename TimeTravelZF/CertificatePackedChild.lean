import TimeTravelZF.CertificatePackedTable

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}



open PRA.Specialize (closed termComp formulaComp)
open TreeScan.Travel.Inputs
namespace Packed
variable {c t : Term n}

open Template (HistoryRow)
open HistoryInduction (Language)

namespace Table
variable (T : Table)

structure Frame (T : Table) (Δ : List (Formula n)) (r x a b : Term n) where
  ready : Proof Δ (T.ready x)
  rootAt : Proof Δ (.eq r (fst x))
  left : Proof Δ (T.plan.offer .zero x a)
  right : Proof Δ (T.plan.offer .one x b)

def initial : Frame T T.inputs root request first last :=
  ⟨.logical (.premise .zero),.logical (.premise (.succ .zero)),
    .logical (.premise (.succ (.succ (.succ .zero)))),
    .logical (.premise (.succ (.succ .zero)))⟩

namespace Frame
variable {T : Table}

def under (h : Frame T Δ r x a b) (A : Formula n) : Frame T (A :: Δ) r x a b :=
  ⟨PRA.under _ h.ready,PRA.under _ h.rootAt,PRA.under _ h.left,PRA.under _ h.right⟩

def call (offered : Proof Δ (T.plan.offer i x c))
    (child : Proof Δ (.eq (.binary T.branch i x) y))
    (smaller : Proof Δ (lower (.unary T.measure x) (.unary .succ (.unary T.measure y))))
    (ok : Proof Δ (T.ready y)) :
    Proof Δ (T.checked y c) := by
  have s := TreeScan.replaceBound (.refl _) (mapOne .succ (mapOne T.measure child.symmEq)) smaller
  have e := (mapTwo T.plan.accept child.symmEq (.refl c)).eqTrans (offered.impElim s)
  exact (T.decode e).impElim ok

def callAt (offered : Proof Δ (T.plan.offer i x c))
    (child : Proof Δ (.eq (.binary T.branch i x) y))
    (smaller : Proof Δ (lower (.unary T.measure x) (.unary .succ (.unary T.measure y))))
    (ok : Proof Δ (T.ready y))
    {w g : Term n} (width : Proof Δ (.eq (.unary T.width y) w))
    (ctx : Proof Δ (.eq (.unary T.context y) g)) :
    Proof Δ ((rules T.language).ok c w g bottom) :=
  (call (T := T) offered child smaller ok).eqTrans
    (mapTwo .nodeCode width (mapTwo .nodeCode ctx (.refl _)))

end Frame
end Table
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold