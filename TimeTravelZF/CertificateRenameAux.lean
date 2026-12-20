import TimeTravelZF.CertificateChainBack

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.RenameCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)

open Aux
open Target (P raw l r)
open Substitution (lift liftEq row getX getD memory run scanWith child)
open Substitution (raised raisedSucc)
variable {m d k : Nat} {xs : List (Term n)}

abbrev R := Program 3
def index (d k i : Nat) := if i < d then i else i+k
theorem indexUp (d k : Nat) : ZF.up (index d k) = index (d+1) k := by
  funext i
  cases i with
  | zero => simp [index,ZF.up]
  | succ i =>
    change (index d k i)+1 = index (d+1) k (i+1)
    simp only [index,Nat.succ_lt_succ_iff]
    split <;> omega

def shift (x : P) := ifLt (lift x) (lift W) (lift x) (add.apply₂ (lift x) (.proj 2))
def branch (j : Nat) (a b : R) :=
  ifZero.apply₃ (lift (Symbol.flag (lhs X) (constNat 2 j))) b a
def wrap (j : Nat) (x : R) := nodeCode.apply₂ (constNat 3 j) x
def stage (i d k : Nat) (s : R) := three (Indexed.key i d) (memory s i d k) k
variable {s : R} {x i : Nat}

theorem shiftEq {u : P} (h : u.eval (row s x d k) = i) :
    (shift u).eval (stage x d k s) = index d k i := by
  rw [shift,eval_ifLt,app₂,eval_add,stage,liftEq,liftEq,project,last₃]
  unfold Substitution.row at h
  rw [h]
  have hd := getD (s := s) (x := x) (d := d) (t := k)
  unfold Substitution.row at hd
  rw [hd]; rfl

theorem branchEq (i j x d k : Nat) (s a b : R) :
    (branch j a b).eval (stage (node i x) d k s) =
      if i = j then a.eval (stage (node i x) d k s) else b.eval (stage (node i x) d k s) := by
  rw [branch,app₃,eval_ifZero,stage,liftEq,Symbol.flagEq,lhsValue,eval_constNat]
  have h := getX (s := s) (x := node i x) (d := d) (t := k)
  unfold Substitution.row at h
  rw [h,fstNode]
  split <;> simp_all

theorem wrapEval (j : Nat) (x : R) (ρ : Fin 3 → Nat) :
    (wrap j x).eval ρ = node j (x.eval ρ) := by rw [wrap,app₂,eval_nodeCode,eval_constNat]

theorem rawAt (s : R) (i x d k : Nat) :
    raw.eval (row s (node i x) d k) = x := by rw [raw,rhsValue,getX,sndNode]

theorem leftAt (s : R) (i a b d k : Nat) :
    l.eval (row s (node i (Coding.pair a b)) d k) = a := by
  rw [l,app₁,rawAt,eval_leftCode,unpair_pair]
theorem rightAt (s : R) (i a b d k : Nat) :
    r.eval (row s (node i (Coding.pair a b)) d k) = b := by
  rw [r,app₁,rawAt,eval_rightCode,unpair_pair]

theorem liftAt {a : P} {y : Nat} (h : a.eval (row s x d k) = y) :
    (lift a).eval (stage x d k s) = y := (liftEq _ _ _ _).trans h

def step :=
  let fields := pairCode.apply₂ (shift l) (shift r)
  let slot := shift raw
  let rel := pairCode.apply₂ (lift l) (shift r)
  let below := lift (fetch raw W)
  let both := pairCode.apply₂ (lift (fetch l W)) (lift (fetch r W))
  branch 0 (wrap 0 fields) (branch 1 (wrap 1 fields) (branch 2 (wrap 2 fields)
    (branch 3 (wrap 3 slot) (branch 4 (wrap 4 slot) (branch 5 (wrap 5 rel)
      (branch 6 (wrap 6 (lift raw)) (branch 7 (wrap 7 (lift raw))
        (branch 8 (wrap 8 below) (branch 9 (wrap 9 both)
          (branch 10 (wrap 10 (lift (fetch raw (succ.apply₁ W)))) (wrap 11 below)))))))))))

def output (j x d k : Nat) (s : R) :=
  let a := (unpair x).1
  let b := (unpair x).2
  let fields := Coding.pair (index d k a) (index d k b)
  if j = 0 then node 0 fields else if j = 1 then node 1 fields else if j = 2 then node 2 fields
  else if j = 3 then node 3 (index d k x) else if j = 4 then node 4 (index d k x)
  else if j = 5 then node 5 (Coding.pair a (index d k b))
  else if j = 6 then node 6 x else if j = 7 then node 7 x
  else if j = 8 then node 8 (run s x d k)
  else if j = 9 then node 9 (Coding.pair (run s a d k) (run s b d k))
  else if j = 10 then node 10 (run s x (d+1) k) else node 11 (run s x d k)

theorem nodeEq (j x d k : Nat) : run step (node j x) d k = output j x d k step := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  let z := node j (Coding.pair a b)
  have hd := getD (s := step) (x := z) (d := d) (t := k)
  have h := rawAt step j (Coding.pair a b) d k
  have l₁ := leftAt step j a b d k
  have r₁ := rightAt step j a b d k
  have prior := liftAt (child h hd (Indexed.fixed _ (right_lt_node _ _)))
  have deep := liftAt (child h ((Symbol.succEval _ _).trans (congrArg Nat.succ hd))
    (Indexed.deeper _ (right_lt_node _ _)))
  have pl := liftAt (child l₁ hd (Indexed.fixed _ (Target.leftSmall _ _ _)))
  have pr := liftAt (child r₁ hd (Indexed.fixed _ (Target.rightSmall _ _ _)))
  rw [Substitution.inspect]
  change (branch 0 _ (branch 1 _ (branch 2 _ (branch 3 _ (branch 4 _ (branch 5 _
    (branch 6 _ (branch 7 _ (branch 8 _ (branch 9 _ (branch 10 _ _))))))))))).eval
    (stage (node j (Coding.pair a b)) d k step) = _
  simp only [branchEq,wrapEval,app₂,eval_pairCode,shiftEq l₁,shiftEq r₁,shiftEq h,
    liftAt h,liftAt l₁,prior,pl,pr,deep,output,unpair_pair]

end TimeTravelZF.Arithmetic.Certificate.RenameCode