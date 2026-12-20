import TimeTravelZF.CertificateVaryingSuccessor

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

variable {T : I → Num}

theorem Address.keep (g : Context env G) (u : Address env G U) :
    UniformTree env (fun j => .keep (G j) (U j)) := by
  intro H h
  obtain ⟨x,e⟩ := g
  obtain ⟨y,f⟩ := h
  obtain ⟨z,k⟩ := u
  exact ⟨BinderCode.keep y x z,fun j => keepEq (f j) (e j) (k j)⟩

theorem Address.cut (g : Context env G) (p : Forms env P)
    (u : Address env (fun j => P j :: G j) U)
    (v : Address env (fun j => (P j).neg :: G j) V) :
    Address env G (fun j => .cut (P j) (U j) (V j)) := by
  obtain ⟨l,a⟩ := u
  obtain ⟨r,b⟩ := v
  obtain ⟨x,e⟩ := p
  obtain ⟨z,c⟩ := g
  exact ⟨BinderCode.cut x z l r,fun j => cutEq (e j) (c j) (a j) (b j)⟩

theorem Address.openTree (g : Context env G) (p : Forms env P) (q : Forms env Q)
    (u : Address env (fun j => P j :: Q j :: (G j).map F.lift) U) :
    UniformTree env (fun j => BinderCode.openTree (P j) (Q j) (G j) (U j)) :=
  (p.and q).witness (p.unpack q (Address.keep (p.add (q.add g.object)) u))

theorem Forms.takeTree (p : Forms env P) (g : Context env G)
    (u : UniformTree env U) (v : UniformTree env V) :
    UniformTree env (fun j => BinderCode.takeTree (P j) (G j) (U j) (V j)) :=
  p.ex.cut (p.witness (UniformTree.keep (p.add g.object) u)) v

theorem Numbers.supplyTree (t : Numbers env T) (g : Context env G) :
    UniformTree env (fun j => BinderCode.supplyTree (T j) (G j)) := by
  have r := t.row (Values.const 0)
  have m : Forms env (fun _ => F.mem 0 1) := Forms.const _
  have b := g.object.add (.bank 0)
  have u := r.instanceAt 0 r r.clash
  have v := UniformTree.keep (m.add (r.add b.object)) u
  have w := (t.supply 0).add b
  have a := Address.openTree w m r (v (m.add (r.add w.object)))
  exact (Forms.const (.bank 0)).takeTree g
    ((t.supply 0).cut a (Forms.bankSupply (Values.const 0) t))
    (UniformTree.constant env .bankExists)

theorem Forms.raised (p : Forms env P) :
    Forms env (fun j => (P j).rename (ZF.up Nat.succ)) := by
  obtain ⟨x,e⟩ := p
  exact ⟨raiseO x,fun j => raiseOEq (e j)⟩

theorem Address.pickFor (t : Numbers env T) (p : Forms env P) (g : Context env G)
    (u : Address env (fun j => (P j).neg :: represents (T j) 0 :: (G j).map F.lift) U)
    (v : UniformTree env V) :
    UniformTree env (fun j => BinderCode.pickFor (T j) (P j) (G j) (U j) (V j)) := by
  have r := t.row (Values.const 0)
  have a := t.representative (Values.const 0)
  have h := a.add g.object
  have e : Address env (fun j => represents (T j) 0 :: (G j).map F.lift)
      (fun j => Tree.instanceAt ((P j).rename (ZF.up Nat.succ)) 0 (U j)) := by
    obtain ⟨x,d⟩ := p.raised
    obtain ⟨y,f⟩ := h
    obtain ⟨z,k⟩ := u
    refine ⟨atZero x y z,fun j => atZeroEq (d j) (f j) ?_⟩
    rw [Der.cancel]; exact k j
  exact r.takeTree g (a.cut (Address.keep h e) v) (t.supplyTree (r.ex.neg.add g))

theorem rowAtTree (a b : I → Nat) (t : Numbers env T) (h : Context env G)
    (r : ∀ j, F.row (T j) 0 ∈ G j) (bad : ∀ j, (represents (T j) 0).neg ∈ G j) :
    UniformTree env (fun j => (rowRep (m := b j) (Nat.succ_pos (a j)) (r j) (bad j)).erase) := by
  direct_tree h
  all_goals
    first
    | code_rows t
    | solve | intro j; apply sameTail; simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
    | simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]
      code_rows t

theorem chooseTree (a b : I → Nat) (t : Numbers env T) (p : Forms env P) (g : Context env G)
    (hi : ∀ j, width (T j) ≤ b j) (bad : ∀ j, (P j).ex.neg ∈ G j)
    (next : ∀ j, Der (a j+1) (b j) ((P j).neg :: represents (T j) 0 :: (G j).map F.lift))
    (u : Address env (fun j => (P j).neg :: represents (T j) 0 :: (G j).map F.lift)
      (fun j => (next j).erase)) :
    UniformTree env (fun j => (chooseFor (hi j) (bad j) (next j)).erase) := by
  have r := t.row (Values.const 0)
  have v := rowAtTree a b t ((t.representative (Values.const 0)).neg.add (r.add g.object))
    (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun _ => List.mem_cons_self ..)
  simp only [forEq]
  exact Address.pickFor t p g u v

end TimeTravelZF.Arithmetic.Certificate.Varying