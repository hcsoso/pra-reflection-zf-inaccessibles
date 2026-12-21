import TimeTravelZF.CertificatePackedExpressions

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

namespace Vector
variable {m j : Nat}
set_option maxHeartbeats 1800000

/-- The first eight fields precede the eight bank entries and seven tail entries.
The first two projections are the immutable root and the decreasing formula. -/
def bank (v : Fin 23 → Term n) (i : Fin 8) := v ⟨8+i.val,by omega⟩
def tail (v : Fin 23 → Term n) (i : Fin 7) := v ⟨16+i.val,by omega⟩

def layout (root a w g input d y i : Term n) (v : Fin 8 → Term n) (t : Fin 7 → Term n) :
    Fin 23 → Term n :=
  let rest : Fin 15 → Term n := fun j =>
    if p : j.val < 8 then v ⟨j.val,p⟩ else t ⟨j.val-8,by omega⟩
  Fin.cases root (Fin.cases a (Fin.cases w (Fin.cases g (Fin.cases input
    (Fin.cases d (Fin.cases y (Fin.cases i rest)))))))

variable {w g input : Term n} {v : Fin 8 → Term n} {t₇ : Fin 7 → Term n}

theorem bankLayout (root a w g input d y i : Term n) (v : Fin 8 → Term n) (t : Fin 7 → Term n) :
    bank (layout root a w g input d y i v t) = v := by
  funext j
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))) j

theorem tailLayout (root a w g input d y i : Term n) (v : Fin 8 → Term n) (t : Fin 7 → Term n) :
    tail (layout root a w g input d y i v t) = t := by
  funext j
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))) j

def measure := programFor (.var (n := 23) 1)

def projected (x : Term n) : Proof Δ (.eq (.unary measure x) (read x 23 1)) :=
  project (.var 1) x

def childSize (x : Term n) (u : Fin 23 → Term n)
    (h : Proof Δ (lower (read x 23 1) (.unary .succ (u 1)))) :
    Proof Δ (lower (.unary measure x) (.unary .succ (.unary measure (pack u)))) :=
  TreeScan.replaceBound (projected x).symmEq
    (mapOne .succ (recover (.var 1) u).symmEq) h

end Vector
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold