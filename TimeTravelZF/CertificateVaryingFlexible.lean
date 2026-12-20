import TimeTravelZF.CertificateVaryingIndex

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

namespace Forms
theorem fixedForm (env : I → Fin n → Nat) (C : F) : Forms env (fun _ => C) := const _
theorem cut (p : Forms env P) (u : UniformTree env U) (v : UniformTree env V) :
    UniformTree env (fun j => .cut (P j) (U j) (V j)) := by
  intro G g
  obtain ⟨l,a⟩ := u (p.add g)
  obtain ⟨r,b⟩ := v (p.neg.add g)
  obtain ⟨x,e⟩ := p
  obtain ⟨z,c⟩ := g
  exact ⟨BinderCode.cut x z l r,fun j => cutEq (e j) (c j) (a j) (b j)⟩
theorem witness (p : Forms env P) (u : UniformTree env U) :
    UniformTree env (fun j => .witness (P j) (U j)) := by
  intro G g
  obtain ⟨l,a⟩ := u (p.add g.object)
  obtain ⟨x,e⟩ := p
  obtain ⟨z,c⟩ := g
  exact ⟨AddressCode.witness x z l,fun j => witnessEq (e j) (c j) (a j)⟩
theorem witnessN (p : Forms env P) (u : UniformTree env U) :
    UniformTree env (fun j => .witnessN (P j) (U j)) := by
  intro G g
  obtain ⟨l,a⟩ := u (p.add g.number)
  obtain ⟨x,e⟩ := p
  obtain ⟨z,c⟩ := g
  exact ⟨AddressCode.witnessN x z l,fun j => witnessNEq (e j) (c j) (a j)⟩
theorem exN (p : Forms env P) : Forms env (fun j => (P j).exN) := by
  obtain ⟨x,e⟩ := p
  refine ⟨cons (.numeral 11) x,fun j => ?_⟩
  rw [consEval,numeralEval,e]; rfl

theorem instanceN (p : Forms env P) (i : Num)
    (q : Forms env (fun j => (P j).instN i)) (u : UniformTree env U) :
    UniformTree env (fun j => .instanceN (P j) i (U j)) := by
  intro G g
  obtain ⟨l,a⟩ := u (q.neg.add g)
  obtain ⟨x,e⟩ := p
  obtain ⟨z,c⟩ := g
  exact ⟨one 9 (AddressCode.pair (quoted x) (.numeral (program (Source.Quote.num i)))) z l,
    fun j => oneEq 9 (pairEq (quotedValue (e j)) (numeralEval _ _)) (c j) (a j)⟩

theorem least (p : Forms env P) (i : Num) (q : Forms env (fun j => (P j).instN i))
    (r : Forms env (fun j => leastNumber (P j))) :
    UniformTree env (fun j => .least (P j) i) := by
  intro G g
  obtain ⟨x,e⟩ := p
  obtain ⟨y,d⟩ := q
  obtain ⟨w,f⟩ := r.neg
  obtain ⟨z,c⟩ := g
  let data := AddressCode.pair
    (AddressCode.pair (quoted x) (.numeral (program (Source.Quote.num i))))
    (AddressCode.pair (quoted y) (quoted w))
  exact ⟨cell 0 (label 26 data) z AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 26 (pairEq (pairEq (quotedValue (e j)) (numeralEval _ _))
      (pairEq (quotedValue (d j)) (quotedValue (f j))))) (c j) (numeralEval _ _) (numeralEval _ _)⟩
end Forms
namespace Flexible
variable (env : I → Fin n → Nat) (a b : I → Nat) (G : I → Ctx)

theorem cut (C : I → F)
    (h : ∀ j, F.Fits (a j) (b j) (C j))
    (p : ∀ j, Der (a j) (b j) ((C j) :: G j))
    (q : ∀ j, Der (a j) (b j) ((C j).neg :: G j))
    (c : Forms env C)
    (u : UniformTree env (fun j => (p j).erase))
    (v : UniformTree env (fun j => (q j).erase)) :
    UniformTree env (fun j => (Der.cut (h j) (p j) (q j)).erase) :=
  c.cut u v

theorem unpack (C D : I → F)
    (h : ∀ j, (C j).conj (D j) ∈ G j)
    (p : ∀ j, Der (a j) (b j) ((C j) :: (D j) :: G j))
    (c : Forms env C)
    (d : Forms env D)
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.unpack (h j) (p j)).erase) :=
  c.unpack d u

theorem split (C D : I → F)
    (h : ∀ j, ((C j).conj (D j)).neg ∈ G j)
    (p : ∀ j, Der (a j) (b j) ((C j).neg :: G j))
    (q : ∀ j, Der (a j) (b j) ((D j).neg :: G j))
    (c : Forms env C)
    (d : Forms env D)
    (u : UniformTree env (fun j => (p j).erase))
    (v : UniformTree env (fun j => (q j).erase)) :
    UniformTree env (fun j => (Der.split (h j) (p j) (q j)).erase) :=
  c.split d u v

theorem doubleNeg (C : I → F)
    (h : ∀ j, (C j).neg.neg ∈ G j)
    (p : ∀ j, Der (a j) (b j) ((C j) :: G j))
    (c : Forms env C)
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.doubleNeg (h j) (p j)).erase) :=
  c.doubleNeg u

theorem witness (C : I → F)
    (h : ∀ j, (C j).ex ∈ G j)
    (p : ∀ j, Der (a j+1) (b j) ((C j) :: (G j).map F.lift))
    (c : Forms env C)
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.witness (h j) (p j)).erase) :=
  c.witness u

theorem witnessN (C : I → F)
    (h : ∀ j, (C j).exN ∈ G j)
    (p : ∀ j, Der (a j) (b j+1) ((C j) :: (G j).map F.liftN))
    (c : Forms env C)
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.witnessN (h j) (p j)).erase) :=
  c.witnessN u

theorem instanceAt (C : I → F) (i : Nat) (fit : ∀ j, i < a j)
    (h : ∀ j, (C j).ex.neg ∈ G j)
    (p : ∀ j, Der (a j) (b j) (((C j).inst i).neg :: G j))
    (c : Forms env C)
    (e : Forms env (fun j => (C j).inst i))
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.instanceAt (fit j) (h j) (p j)).erase) :=
  c.instanceAt i e u
theorem instanceN (C : I → F) (i : Num) (fit : ∀ j, width i ≤ b j)
    (h : ∀ j, (C j).exN.neg ∈ G j)
    (p : ∀ j, Der (a j) (b j) (((C j).instN i).neg :: G j))
    (c : Forms env C)
    (e : Forms env (fun j => (C j).instN i))
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.instanceN (fit j) (h j) (p j)).erase) :=
  c.instanceN i e u
end Flexible

end TimeTravelZF.Arithmetic.Certificate.Varying