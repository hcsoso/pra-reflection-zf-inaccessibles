import TimeTravelZF.WitnessContexts

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Witness
open Script.Scan ZF.Bisimulation Rename Lowering
open Source.Schema (selectP relationP)
open Transfer (atMap)

variable {a b x y d r k : Term n} {s : Program 2} {c j : Nat}

open Single
open Source.Matrix (witnessP unpackP flipP)
variable {xs : Fin 2 → Term n} {p g u v h l : Program 2} {q : Program 3}

def Has (xs : Fin 2 → Term n) (g p : Program 2) := present (.app g xs) (.app p xs)
def Checked (q : Program 3) (xs : Fin 2 → Term n) (p g : Program 2) :=
  rawAt q (.app p xs) (.app g xs)

def listEq (xs : Fin 2 → Term n) (u g : Program 2) :
    Proof Δ (.eq (.app (Source.Matrix.cons u g) xs) (push (.app u xs) (.app g xs))) :=
  binaryComp .nodeCode u g xs (.refl _) (.refl _)

def here (xs : Fin 2 → Term n) (u g : Program 2) :
    Proof Δ (Has xs (Source.Matrix.cons u g) u) :=
  memTransport (listEq xs u g) (.refl _) (presentHead _ _)

def later (u : Program 2) (m : Proof Δ (Has xs g v)) :
    Proof Δ (Has xs (Source.Matrix.cons u g) v) :=
  memTransport (listEq xs u g) (.refl _) (presentTail _ m)

def witness (paths : Compare.BinderPaths q) (mem : Proof Δ (Has xs g (fixed 10 u)))
    (shift : Shift Δ xs g h) (child : Proof Δ (Checked q xs p (Source.Matrix.cons u h))) :
    Proof Δ (Checked q xs (witnessP u g p) g) :=
  Compare.witness paths (u := u) (f := g) (.refl _) (.refl _)
    (memTransport (.refl _) (fixedEq 10 (.refl _)).symmEq mem) shift
    (transport (.refl _) (listEq xs u h).symmEq child)

def instantiate (paths : Compare.BinderPaths q) (mem : Proof Δ (Has xs g (fixed 8 (fixed 10 u))))
    (inst : Proof Δ (.eq (Inst.result (.app u xs) (.numeral j)) (.app v xs)))
    (child : Proof Δ (Checked q xs p (Source.Matrix.cons (fixed 8 v) g))) :
    Proof Δ (Checked q xs (Source.Clause.openP u (constNat 2 j) g p) g) := by
  refine Compare.openRule paths (u := u) (f := g) (.refl _) (numeralEquation xs j) (.refl _)
    (memTransport (.refl _) (fixedEq 8 (fixedEq 10 (.refl _))).symmEq mem) ?_
  exact transport (.refl _) (binaryComp .nodeCode _ g xs (fixedEq 8 inst.symmEq) (.refl _)).symmEq child

def unpack (paths : Compare.Paths q) (mem : Proof Δ (Has xs g (both u v)))
    (child : Proof Δ (Checked q xs p (Source.Matrix.cons u (Source.Matrix.cons v g)))) :
    Proof Δ (Checked q xs (Source.Matrix.unpackP u v g p) g) :=
  Compare.unpackPair paths (u := u) (v := v) (c := g) (.refl _) (.refl _) (.refl _)
    (memTransport (.refl _) (fixedEq 9 (binaryComp .pairCode u v xs (.refl _) (.refl _))).symmEq mem)
    (transport (.refl _) (binaryComp .nodeCode u _ xs (.refl _) (listEq xs v g)).symmEq child)

def split (paths : Compare.Paths q) (mem : Proof Δ (Has xs g (fixed 8 (both u v))))
    (left : Proof Δ (Checked q xs p (Source.Matrix.cons (fixed 8 u) g)))
    (right : Proof Δ (Checked q xs l (Source.Matrix.cons (fixed 8 v) g))) :
    Proof Δ (Checked q xs (Source.Clause.branch u v g p l) g) :=
  Compare.branch paths (u := u) (v := v) (c := g) (.refl _) (.refl _) (.refl _)
    (memTransport (.refl _) (fixedEq 8 (fixedEq 9 (binaryComp .pairCode u v xs (.refl _) (.refl _)))).symmEq mem)
    (transport (.refl _) (binaryComp .nodeCode _ g xs (fixedEq 8 (.refl (.app u xs))) (.refl _)).symmEq left)
    (transport (.refl _) (binaryComp .nodeCode _ g xs (fixedEq 8 (.refl (.app v xs))) (.refl _)).symmEq right)

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
