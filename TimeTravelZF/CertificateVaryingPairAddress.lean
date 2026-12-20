import TimeTravelZF.CertificateVaryingShell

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

namespace TermCode
variable {p o : Nat} {q : Num}

open Aux.Trace
variable {op : Op} {i₁ i₂ : Num} {T S : I → Num}

variable {W : I → Tree}

theorem splitAddress (g : Context env G) (p : Forms env P) (q : Forms env Q)
    (u : Address env (fun j => (P j).neg :: G j) U)
    (v : Address env (fun j => (Q j).neg :: G j) V) :
    Address env G (fun j => .split (P j) (Q j) (U j) (V j)) := by
  obtain ⟨l,a⟩ := u
  obtain ⟨r,b⟩ := v
  obtain ⟨x,e⟩ := p
  obtain ⟨y,d⟩ := q
  obtain ⟨z,c⟩ := g
  exact ⟨fork x y z l r,fun j => forkEq (e j) (d j) (c j) (a j) (b j)⟩

theorem chooseUniform (a b : I → Nat) (t : Numbers env T) (g : Context env G) :
    UniformTree env (fun j => chooseProof (a j) (b j) (T j) (G j)) :=
  rowAtTree a b t.identity
    ((t.identity.representative (Values.const 0)).neg.add ((t.identity.row (Values.const 0)).add g.object))
    (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun _ => List.mem_cons_self ..)

namespace PairContext
variable (h : PairContext env K T S P G)
include h

theorem output : Context env (fun j => outCtx (T j) (S j) (P j) (G j)) :=
  (h.left.identity.representative (Values.const 1)).add
    ((h.right.identity.representative (Values.const 0)).add (h.relation.add h.outer.object.object))

theorem read (l : Address env (fun j => leftCtx false (K j) (T j) (S j) (P j) (G j)) U)
    (r : Address env (fun j => rightCtx false (K j) (T j) (S j) (P j) (G j)) V)
    (w : Address env (fun j => outCtx (T j) (S j) (P j) (G j)) W) :
    UniformTree env (fun j => readShell (K j) (T j) (S j) (P j) (G j) (U j) (V j) (W j)) := by
  have a := h.left.valueAt h.offset.next.next (fun _ => by omega) 1 (by decide)
  have b := h.right.valueAt h.offset.next.next (fun _ => by omega) 0 (by decide)
  have c := h.relation
  have x := h.left.identity.representative (Values.const 1)
  have y := h.right.identity.representative (Values.const 0)
  have g := h.beforeRead
  have k := Address.keep h.output w
  have left := Address.cut (y.add g) x (k (x.add (y.add g))) l
  have both := Address.cut g y left r
  have inner := b.unpack c (Address.keep g both)
  have e := (a.and (b.and c)).ex
  have o := e.add h.outer.object
  exact e.witness (Address.openTree o a (b.and c) (inner (a.add ((b.and c).add o.object))))

theorem give (a b : I → Nat)
    (l : Address env (fun j => leftCtx true (K j) (T j) (S j) (P j) (G j)) U)
    (r : Address env (fun j => rightCtx true (K j) (T j) (S j) (P j) (G j)) V)
    (w : Address env (fun j => outCtx (T j) (S j) (P j).neg (G j)) W) :
    UniformTree env (fun j => giveShell (a j) (b j) (K j) (T j) (S j) (P j) (G j)
      (U j) (V j) (W j)) := by
  have x := h.left.valueAt h.offset.next.next (fun _ => by omega) 1 (by decide)
  have y := h.right.valueAt h.offset.next.next (fun _ => by omega) 0 (by decide)
  have c := h.relation
  have g := h.beforeGive
  have out := (h.left.identity.representative (Values.const 1)).add
    ((h.right.identity.representative (Values.const 0)).add (c.neg.add h.outer.object.object))
  have k := Address.keep out w
  have tailCtx := (y.and c).neg.add g
  have right := splitAddress tailCtx y c r (k (c.neg.add tailCtx))
  have both := splitAddress g x (y.and c) l right
  have bodyForm := x.and (y.and c)
  have first := bodyForm.ex.neg.add ((h.left.identity.representative (Values.const 0)).add h.outer.object)
  have secondCtx : (fun j => giveOuter (K j) (T j) (S j) (P j) (G j)) =
      (fun j => (body (K j) (T j) (S j) (P j)).neg :: rightRep (S j) ::
        (firstChoice (K j) (T j) (S j) (P j) (G j)).map F.lift) := by
    funext j
    simp only [giveOuter,body,firstChoice,leftRep,rightRep,List.map_cons,liftRep]
  rw [secondCtx] at both
  have choice := Address.pickFor h.right.identity bodyForm first both
    (chooseUniform (fun j => a j+1) b h.right first)
  exact Address.pickFor h.left.identity bodyForm.ex h.outer (choice first)
    (chooseUniform a b h.left h.outer)

end PairContext
end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying