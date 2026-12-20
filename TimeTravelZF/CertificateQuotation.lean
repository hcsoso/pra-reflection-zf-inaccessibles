import TimeTravelZF.CertificateGateChain

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Quotation
open Program Stopping Coding Indexed Scan.MP
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Source.Quote (lit mk num form op contextP addr)
open Lowering (fixed cellP)

/-- Only literals and the two binary constructors are interpreted here.
The constructor at the head of a node has outer composition arity one,
while the pairing program has outer composition arity three. -/
def arity (p : Program 2) := lhs (rhs p)
def payload := rhs (rhs X)
def children := rhs payload
def left := fetch (lhs children) W
def right := fetch (lhs (rhs children)) W
def step :=
  let binary := ifZero.apply₃ (pred.apply₁ (arity (lhs payload)))
    (nodeCode.apply₂ left right) (pairCode.apply₂ left right)
  ifZero.apply₃ (lhs X) (.zero 2)
    (ifZero.apply₃ (pred.apply₁ (arity X)) (succ.apply₁ left) binary)

def read (p : Nat) := atKey step p 0
def correct (p : Program 2) := ∀ ρ, read (program p) = p.eval ρ

def frame (q f xs : Nat) := node 3 (node q (node f xs))

theorem firstChild (q f x t : Nat) :
    left.eval (env step (frame q f (node x t)) 0) = read x := by
  apply lookup _ (width _ _ _) (Indexed.fixed _ _)
  · simp only [children,payload,frame,lhsValue,rhsValue,Indexed.source,fstNode,sndNode]
  · exact Nat.lt_trans (left_lt_node _ _) (Nat.lt_trans (right_lt_node _ _)
      (Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _)))

theorem secondChild (q f x y t : Nat) :
    right.eval (env step (frame q f (node x (node y t))) 0) = read y := by
  apply lookup _ (width _ _ _) (Indexed.fixed _ _)
  · simp only [children,payload,frame,lhsValue,rhsValue,Indexed.source,fstNode,sndNode]
  · exact Nat.lt_trans (left_lt_node _ _) (Nat.lt_trans (right_lt_node _ _)
      (Nat.lt_trans (right_lt_node _ _) (Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _))))

theorem zero : correct (.zero 2) := by
  intro ρ
  rw [read,program,evalScan]
  conv => lhs; arg 1; unfold step
  rw [app₃,eval_ifZero,lhsValue,Indexed.source,fstNode,ite_eq_left rfl]
  rfl

theorem successor (p : Program 2) (h : correct p) : correct (succ.apply₁ p) := by
  intro ρ
  change read (frame 1 (program succ) (node (program p) 0)) = _
  rw [read,evalScan]
  conv => lhs; arg 1; unfold step
  rw [app₃,eval_ifZero,app₃,eval_ifZero,app₁ pred,eval_pred,app₁ succ left,firstChild,h ρ]
  simp only [arity,frame,lhsValue,rhsValue,Indexed.source,fstNode,sndNode,↓reduceIte,Nat.reduceSub,
    Nat.succ_ne_zero]
  rw [app₁]

theorem literal (i : Nat) : correct (lit i) := by
  induction i with
  | zero => exact zero
  | succ i ih => exact successor _ ih

theorem binary (q a x y : Nat) :
    read (frame 2 (node 3 (node q a)) (node x (node y 0))) =
      if q - 1 = 0 then node (read x) (read y) else pair (read x) (read y) := by
  rw [read,evalScan]
  conv => lhs; arg 1; unfold step
  rw [app₃,eval_ifZero,app₃,eval_ifZero,app₁ pred,eval_pred,
    app₃,eval_ifZero,app₁ pred,eval_pred,app₂,eval_nodeCode,app₂,eval_pairCode,firstChild,secondChild]
  simp only [arity,payload,frame,lhsValue,rhsValue,Indexed.source,fstNode,sndNode,↓reduceIte,
    Nat.reduceSub,Nat.succ_ne_zero]

theorem nodeApp {a b : Program 2} (u : correct a) (v : correct b) :
    correct (nodeCode.apply₂ a b) := by
  intro ρ
  rw [apply₂,program,args,args,args]
  rw [show program nodeCode = node 3 (node 1 (node (program succ) (node (program pairCode) 0)))
      by rfl]
  rw [← frame,binary,ite_eq_left (by decide),u ρ,v ρ]
  exact (eval_nodeCode _ _).symm

theorem pairApp {a b : Program 2} (u : correct a) (v : correct b) :
    correct (pairCode.apply₂ a b) := by
  intro ρ
  have outer : ∃ e, program pairCode = node 3 (node 3 e) := by
    unfold pairCode ifLt apply₃
    rw [program]
    exact ⟨_,rfl⟩
  obtain ⟨e,h⟩ := outer
  rw [apply₂,program,args,args,args,h,← frame,binary,ite_eq_right (by decide),u ρ,v ρ]
  exact (eval_pairCode _ _).symm

end TimeTravelZF.Arithmetic.Certificate.Quotation