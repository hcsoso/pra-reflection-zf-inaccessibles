import TimeTravelZF.AfterProgram

/-! Build the preparatory tape and evidence for ordinary draws.
A bank request for level n uses the n preceding inserts in reverse
birth order. A new bank needs two draws before the return. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def trailStep : Program 3 := nodeCode.apply₂ (add.apply₂ (.proj 2) (.proj 0)) (.proj 1)
def trailCode : Program 2 := .recNat (.zero 1) trailStep

theorem eval_trailCode (n first : Nat) :
    trailCode.eval (two n first) = listCode id (trail first n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change trailStep.eval (three n (trailCode.eval (two n first)) first) = _
    rw [ih]
    simp only [trailStep, app₂, project, first₃, second₃, last₃, eval_add, eval_nodeCode,
      trail, listCode_cons, id_eq]

namespace Plans
def mk (a b : Program 3) := pairCode.apply₂ a b
def cons (a b : Program 3) := nodeCode.apply₂ a b
def lit := constNat 3
def inc (a : Program 3) (k : Nat) := add.apply₂ a (lit k)
def base := leftCode.apply₁ (.proj 0 : Program 3)
def widthP := rightCode.apply₁ (.proj 0 : Program 3)
def payload := bodyP (leftCode.apply₁ (.proj 1 : Program 3))
def get (a : Program 3) := readSlot.apply₃ (rightCode.apply₁ (.proj 1))
  (rightCode.apply₁ (.proj 2)) a
def drawP (x k : Program 3) := fixed 0 (mk x k)
def answer (h a e : Program 3) := mk h (mk (get (fixed 8 a)) e)

def commonPlan : Program 3 :=
  let z := lit 0
  let edge := fun i => fixed 2 (mk (inc i 1) z)
  let paths := fixed 9 (mk (edge (leftCode.apply₁ payload)) (edge (rightCode.apply₁ payload)))
  let target := fixed 10 (fixed 9 (mk (fixed 3 z) paths))
  let y := inc widthP 1
  let atom := fixed 0 z
  let proof := fixed 2 (mk (fixed 1 (cons y z)) (fixed 2 (mk atom atom)))
  answer (cons (drawP base (lit 1)) z) target (fixed 3 (mk y proof))

def bankWith (target : Program 3) : Program 3 :=
  let a := inc widthP 3
  let b := inc widthP 4
  let i := inc widthP 6
  let z := lit 0
  let h := cons (drawP b (lit 1)) (cons (drawP base (lit 3)) z)
  answer h target (fixed 3 (mk i (fixed 1 (cons a (cons b (cons i z))))))

def bankPlan := bankWith (fixed 10 (fixed 4 (lit 0)))

def supplyPlan : Program 3 :=
  let b := leftCode.apply₁ payload
  let q := rightCode.apply₁ payload
  let bank := bodyP (get (fixed 4 b))
  let x := tagP bank
  let i := tagP (bodyP (bodyP bank))
  let n := numberAt.apply₂ (leftCode.apply₁ (.proj 2)) q
  let top := add.apply₂ widthP n
  let row := cons top (trailCode.apply₂ n widthP)
  let proof := fixed 2 (mk (fixed 1 (cons i row)) (fixed 1 row))
  let z := lit 0
  let target := fixed 10 (fixed 9 (mk (fixed 1 (mk z (inc b 1))) (fixed 5 (mk q z))))
  answer (cons (drawP x (inc n 1)) z) target (fixed 3 (mk top proof))

variable (N : Nat) (z : Config) (Γ : Ctx) (w : Frame) (xs : Slots)

theorem eval_commonPlan (i j : Nat) :
    commonPlan.eval (prepareInput N z (.commonRoof i j) Γ w xs) =
      let y := z.board.now.dots.length + 1
      requestFor [.draw (retained N (seed N) z.history 0) 1] Γ xs (common i j)
        (.witness y (.pair (.slots [y]) (.pair .atom .atom))) := by
  simp only [commonPlan, prepareInput, instruction, answer, mk, get, cons, drawP, fixed, inc,
    base, lit, payload, widthP, app₁, app₂, app₃, project, first₃, second₃, last₃,
    eval_constNat, eval_bodyP, body_node, eval_leftCode, eval_rightCode, unpair_pair, eval_add,
    eval_nodeCode, eval_pairCode, requestFor, common, formulaCode, evidenceCode, listCode_cons,
    listCode_nil, id_eq]
  rfl

private theorem tape_two (x y : Nat) :
    tape [.draw x 3,.draw y 1] = node (node 0 (pair y 1)) (node (node 0 (pair x 3)) 0) := rfl

private theorem bank_with (target : Program 3) (x n op g w s : Nat) :
    let ρ := three (pair x n) (pair op g) (pair w s)
    (bankWith target).eval ρ =
      pair (tape [.draw x 3, .draw (n+4) 1])
        (pair (readSlot.eval (three g s (node 8 (target.eval ρ))))
          (evidenceCode (.witness (n+6) (.slots [n+3,n+4,n+6])))) := by
  simp only [bankWith, answer, mk, get, cons, drawP, fixed, inc, base, lit,
    widthP, app₁, app₂, app₃, project, first₃, second₃, last₃, eval_constNat,
    eval_leftCode, eval_rightCode, unpair_pair, eval_add, eval_nodeCode, eval_pairCode,
    tape_two, evidenceCode, listCode_cons, listCode_nil, id_eq]

private theorem banks_eval (ρ : Fin 3 → Nat) :
    (fixed 10 (fixed 4 (lit 0))).eval ρ = formulaCode banks := by
  simp only [fixed, lit, app₂, eval_constNat, eval_nodeCode, banks, formulaCode]

theorem eval_bankPlan :
    bankPlan.eval (prepareInput N z .bankExists Γ w xs) =
      let a := z.board.now.dots.length + 3
      let b := z.board.now.dots.length + 4
      let i := z.board.now.dots.length + 6
      requestFor [.draw (retained N (seed N) z.history 0) 3, .draw b 1] Γ xs banks
        (.witness i (.slots [a,b,i])) := by
  simp only [bankPlan, prepareInput, bank_with, banks_eval, requestFor, formulaCode]

theorem eval_supplyPlan (b : Nat) (q : Num) {B : Body} {x y i : Nat}
    (read : xs[slot (.bank b) Γ]? = some (B,.slots [x,y,i])) :
    supplyPlan.eval (prepareInput N z (.bankSupply b q) Γ w xs) =
      let n := q.eval w.nums
      let top := z.board.now.dots.length+n
      let row := top :: trail z.board.now.dots.length n
      requestFor [.draw x (n+1)] Γ xs (supply q b)
        (.witness top (.pair (.slots (i :: row)) (.slots row))) := by
  have hit := eval_readSlot read
  simp only [formulaCode, evidenceCode] at hit
  simp only [supplyPlan, prepareInput, instruction, answer, mk, get, cons, drawP, fixed, inc,
    lit, payload, widthP, app₁, app₂, app₃, project, first₃, second₃, last₃, eval_constNat,
    eval_bodyP, body_node, eval_tagP, tag_node, eval_leftCode, eval_rightCode, unpair_pair,
    eval_add, eval_nodeCode, eval_pairCode, eval_numberAt, eval_trailCode, hit, requestFor,
    supply, formulaCode, evidenceCode, listCode_cons, id_eq]
  rfl

end Plans
end TimeTravelZF.Aux.Replay.Numeric
