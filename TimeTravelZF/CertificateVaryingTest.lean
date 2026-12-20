import TimeTravelZF.CertificateVaryingTransport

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

theorem pairInj {a b c d : Nat} :
    Coding.pair a b = Coding.pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have := congrArg Coding.unpair h
    simpa only [unpair_pair,Prod.mk.injEq] using this
  · rintro ⟨rfl,rfl⟩; rfl

theorem nodeInj {a b c d : Nat} : node a b = node c d ↔ a = c ∧ b = d := by
  simp only [node,Nat.add_right_cancel_iff,pairInj]

theorem termInj {a b : Signed.Term} : a.code = b.code ↔ a = b := by
  constructor
  · intro h
    simpa only [Signed.Term.decode_code,Option.some.injEq] using congrArg Signed.Term.decode h
  · exact congrArg _

theorem formInj (a b : F) : formulaCode a = formulaCode b ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp [formulaCode,nodeInj,pairInj,termInj, *]

def search (c g : Term n) := Term.binary Lists.member g c
theorem searchEq (h : eval ρ x = formulaCode C) (g : eval ρ y = ctxCode Γ) :
    eval ρ (search x y) = 1 ↔ C ∈ Γ := by
  rw [search,binaryEval,h,g,ctxCode,Lists.eval_member]
  simp only [formInj,exists_eq_right]

def check (p yes no : Term n) :=
  choose p no (choose (.unary .pred p) yes no)
theorem checkEq (ρ : Fin n → Nat) (p yes no : Term n) :
    eval ρ (check p yes no) = if eval ρ p = 1 then eval ρ yes else eval ρ no := by
  rw [check,Traversal.select,Traversal.select,predEval]
  split <;> split <;> first | rfl | omega | split <;> omega

theorem Context.pull (h : Context env G) (P : I → Prop) :
    Context (fun j : Subtype P => env j.val) (fun j => G j.val) := by
  obtain ⟨g,e⟩ := h
  exact ⟨g,fun j => e j.val⟩

theorem branch (P : I → Prop) (test : Term n) (hit : ∀ j, eval (env j) test = 1 ↔ P j)
    (T : I → Tree) (L : Subtype P → Tree) (R : Subtype (fun j => ¬ P j) → Tree)
    (le : ∀ j, T j.val = L j) (re : ∀ j, T j.val = R j)
    (p : UniformTree (fun j : Subtype P => env j.val) L)
    (q : UniformTree (fun j : Subtype (fun j => ¬ P j) => env j.val) R) :
    UniformTree env T := by
  intro G g
  obtain ⟨l,a⟩ := p (g.pull P)
  obtain ⟨r,b⟩ := q (g.pull (fun j => ¬ P j))
  refine ⟨check test l r,fun j => ?_⟩
  rw [checkEq]
  split
  · next e =>
    have h := (hit j).mp e
    have t : T j = L ⟨j,h⟩ := le ⟨j,h⟩
    rw [t]
    exact a ⟨j,h⟩
  · next e =>
    have h := mt (hit j).mpr e
    have t : T j = R ⟨j,h⟩ := re ⟨j,h⟩
    rw [t]
    exact b ⟨j,h⟩

theorem decideContext (C : F) (g : Context env G) (a b : I → Nat) (H : I → Ctx)
    (d : ∀ j, Decidable (C ∈ G j))
    (l : ∀ j, C ∈ G j → Der (a j) (b j) (H j))
    (r : ∀ j, C ∉ G j → Der (a j) (b j) (H j))
    (p : UniformTree (fun j : {j // C ∈ G j} => env j.val)
      (fun j => (l j.val j.property).erase))
    (q : UniformTree (fun j : {j // C ∉ G j} => env j.val)
      (fun j => (r j.val j.property).erase)) :
    UniformTree env (fun j => (@dite _ (C ∈ G j) (d j) (l j) (r j)).erase) := by
  obtain ⟨x,h⟩ := g
  refine branch (fun j => C ∈ G j) (search (fixed C) x)
    (fun j => searchEq (fixedEq _ _) (h j)) _ _ _ ?_ ?_ p q
  · intro j; rw [dite_eq_left j.property]
  · intro j; rw [dite_eq_right j.property]

end TimeTravelZF.Arithmetic.Certificate.Varying