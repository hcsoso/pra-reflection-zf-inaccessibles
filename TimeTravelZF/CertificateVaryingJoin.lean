import TimeTravelZF.CertificateVaryingPosition

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}
open Scan (cons)
open Scan.MP (fstNode sndNode)
open TreeScan.Travel.Inputs
open TupleCode (call first rest firstEval restEval predEval binaryEval)
open Pattern (eval consEval numeralEval)
open Traversal (choose select)
variable {d : Bool} {ρ : Fin n → Nat} {x y z : Term n} {s a b : Nat}
open AddressCode (ctxCode extend one oneEq quoted quotedValue cell cellEq label labelEq pairEq unpack unpackEq)
variable {C D : F} {u v : Tree} {w l r : Term n}

open Descend
open Der (openBoth)
open AddressCode (liftO liftN liftOEq liftNEq pack packValue witness witnessEq witnessN witnessNEq)
variable {Δ : Ctx} {t : Tree}
open F Relation
variable {i : Num}

open BinderCode
variable {I : Type} {env : I → Fin n → Nat} {G H : I → Ctx} {U V : I → Tree}

open Der

open Agreement
variable {P Q : I → F} {K : I → Nat}

variable {L M : I → Nat}

theorem Forms.iff (p : Forms env P) (q : Forms env Q) :
    Forms env (fun j => (P j).iff (Q j)) :=
  (p.imp q).and (q.imp p)

theorem Values.middle (x : Values env K) (z : Values env M) (h : Nat) :
    Forms env (fun j => Join.middle h (K j) (M j)) :=
  (((Values.const (h+4)).entry x.next (Values.const 0)).and
    ((Values.const (h+3)).entry z.next (Values.const 0))).ex

theorem Values.joinTest (x : Values env K) (z : Values env M) (h : Nat) :
    Forms env (fun j => (Relation.entry h (K j) (M j)).iff (Join.restricted h (K j) (M j))) :=
  ((Values.const h).entry x z).iff ((x.memberAt (Values.const (h+1))).and ((z.memberAt (Values.const (h+1))).and (x.middle z h)))

theorem joinOuter (z : Nat) :
    ((entry (0+2) 0 1).iff (Join.restricted (0+2) 0 1)).all.inst z =
      ((entry (0+1) 0 (z+1)).iff (Join.restricted (0+1) 0 (z+1))).all := rfl
theorem joinInner (x z : Nat) :
    ((entry (0+1) 0 (z+1)).iff (Join.restricted (0+1) 0 (z+1))).inst x =
      (entry 0 x z).iff (Join.restricted 0 x z) := rfl
theorem negativeInst (A : F) (x : Nat) : A.neg.inst x = (A.inst x).neg := rfl

set_option maxHeartbeats 650000 in
theorem generalJoinAt (a b : I → Nat) (x : Values env K) (y : Values env L) (z : Values env M)
    (h : Context env G)
    (hx : ∀ j, K j < a j) (hy : ∀ j, L j < a j) (hz : ∀ j, M j < a j)
    (l : ∀ j, sameAt (K j) (L j) ∈ G j) (r : ∀ j, sameAt (M j) (L j) ∈ G j)
    (bad : ∀ j, (sameAt (K j) (M j)).neg ∈ G j) :
    UniformTree env (fun j =>
      (sameJoin (m := b j) (hx j) (hy j) (hz j) (l j) (r j) (bad j)).erase) := by
  have c : Values env (fun _ => 0) := Values.const _
  have b0 : Forms env (fun _ => bisimAt 0) := Forms.const _
  have x3 := x.next.next.next
  have z3 := z.next.next.next
  have x4 := x3.next
  have y4 := y.next.next.next.next
  have z4 := z3.next
  have first := c.entry x.next y.next
  have second := c.entry z.next.next y.next.next
  have cover := (z3.memberAt c).and (Forms.const (closedUnderMembers 0))
  have body := (x3.memberAt c).and cover
  have e := c.entry x4 z4
  have test := x4.joinTest z4 0
  have half := c.joinTest z4.next 1
  have mid := x4.middle z4 0
  have inner := (z4.memberAt (Values.const 1)).and mid
  have outer := (x4.memberAt (Values.const 1)).and inner
  have order := (x3.before c).and (z3.before c)
  have pair := (Forms.const (.roof 0)).and order
  change UniformTree env (fun j =>
      (sameJoin (m := b j) (hx j) (hy j) (hz j) (l j) (r j) (bad j)).erase)
  direct_tree h
  all_goals try intro j; first | rfl | simp only [Der.cancel,criterionInst,List.map_cons]
  · exact b0.and first
  · exact b0
  · exact first
  · exact b0.and second
  · exact b0
  · exact second
  · exact first
  · exact body.ex
  · exact body
  · exact x3.memberAt c
  · exact cover
  · exact z3.memberAt c
  · exact second
  · exact b0.and (c.entry x4.next z4.next)
  · exact b0.and e
  · exact e
  · exact (b0.and e).neg
  · exact z4
  · simp only [negativeInst,joinOuter]; exact half.all.neg
  · simp only [joinOuter]; exact half.all
  · exact e.neg
  · exact half.neg
  · exact x4
  · simp only [negativeInst,joinInner]; exact test.neg
  · simp only [joinInner]; exact test
  · exact half.all
  · exact test
  · exact e.imp outer
  · exact outer.imp e
  · exact outer
  · exact x4.memberAt (Values.const 1)
  · exact inner
  · exact z4.memberAt (Values.const 1)
  · exact mid
  · exact ((Values.const 4).entry x4.next c).and ((Values.const 3).entry z4.next c)
  · exact y4
  · exact ((Values.const 3).entry x4 y4).and ((Values.const 2).entry z4 y4)
  · exact (Values.const 3).entry x4 y4
  · exact (Values.const 2).entry z4 y4
  · exact pair.ex
  · exact pair
  · exact order
  · exact x3.before c
  · exact z3.before c
  · exact body.ex.neg
  · exact (x4.memberAt c).and ((z4.memberAt c).and (Forms.const (closedUnderMembers 0)))
  · simp only [Der.cancel]
    exact body
  · exact x3
  · exact z3
  · exact cover.neg
  · exact body.neg
  · exact x.next.next
  · exact z.next.next

end TimeTravelZF.Arithmetic.Certificate.Varying