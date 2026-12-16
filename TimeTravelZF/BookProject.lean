import TimeTravelZF.BookCommute

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Encode
open Source.Quote
variable {a b c d : Term n} {f h u v : Program 2}
def code (s : Site) : Term n := raw s.tree s.gamma
def select (b : Bool) (x : Term n) := if b then rhs x else lhs x

def leftEq (j : Nat) (f h u v : Program 2)
    (e : Proof Δ (.eq x (val (cellP j f h u v)))) :
    Proof Δ (.eq (lhs x) (val u)) := by
  have k := e.eqTrans (cell j (ident f) (ident h) (ident u) (ident v))
  exact (mapOne .leftCode (mapOne .rightCode (mapOne .pred k))).eqTrans (cellLeft _ _ _ _ _)

def rightEq (j : Nat) (f h u v : Program 2)
    (e : Proof Δ (.eq x (val (cellP j f h u v)))) :
    Proof Δ (.eq (rhs x) (val v)) := by
  have k := e.eqTrans (cell j (ident f) (ident h) (ident u) (ident v))
  exact (mapOne .rightCode (mapOne .rightCode (mapOne .pred k))).eqTrans (cellRight _ _ _ _ _)

variable {s z : Site} {p : List Bool} {side : Bool}

theorem uncons (h : Reach s (side :: p) z) :
    Reach s [side] (advance s side) ∧ Reach (advance s side) p z := by
  cases h with
  | keep k => exact ⟨.keep .here,k⟩
  | left k => exact ⟨.left .here,k⟩
  | right k => exact ⟨.right .here,k⟩
  | unpack k => exact ⟨.unpack .here,k⟩
  | obj k => exact ⟨.obj .here,k⟩
  | num k => exact ⟨.num .here,k⟩

set_option maxHeartbeats 1000000 in
def project (edge : Reach s [side] (advance s side)) (e : Proof Δ (.eq x (code s))) :
    Proof Δ (.eq (select side x) (code (advance s side))) := by
  rcases s with ⟨t,i,m,Γ⟩
  cases side <;> cases t <;> try (apply False.elim; cases edge; done)
  all_goals
    simp only [code,raw,addr] at e
    first | exact leftEq _ _ _ _ _ e | exact rightEq _ _ _ _ _ e

def resolve {s : Site} {x : Term n} (p : List Bool) (path : Reach s p z)
    (e : Proof Δ (.eq x (code s))) :
    Proof Δ (.eq (descend p x) (code z)) := by
  match p with
  | [] =>
    have same : s = z := path.read
    subst z
    exact e
  | side :: p =>
    have h := uncons path
    exact resolve p h.2 (project h.1 e)
termination_by structural p

def exactAddress {j : Nat} (path : Reach (startAt j) p z) :
    Proof Δ (.eq (address (j,p)) (code z)) :=
  resolve p path (commute (book j).tree (book j).ctx)

def context {j : Nat} (path : Reach (startAt j) p z) :
    Proof Δ (.eq (ctx (address (j,p))) (val (env z.gamma))) :=
  (ctxMap (exactAddress path)).eqTrans (Stock.addressContext _ _ _ _)
end Encode
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
