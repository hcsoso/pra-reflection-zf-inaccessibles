import TimeTravelZF.CertificateBinderWriter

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

def Context (env : I → Fin n → Nat) (G : I → Ctx) : Prop :=
  ∃ g : Term n, ∀ j, eval (env j) g = ctxCode (G j)
def Address (env : I → Fin n → Nat) (G : I → Ctx) (U : I → Tree) : Prop :=
  ∃ a : Term n, ∀ j, eval (env j) a = program (addr (U j) (G j))
def UniformTree (env : I → Fin n → Nat) (U : I → Tree) : Prop :=
  ∀ ⦃G : I → Ctx⦄, Context env G → Address env G U

theorem Context.add (C : F) (g : Context env G) :
    Context env (fun j => C :: G j) := by
  obtain ⟨x,h⟩ := g
  exact ⟨cons (fixed C) x,fun j => extend (fixedEq _ C) (h j)⟩
theorem Context.object (g : Context env G) :
    Context env (fun j => (G j).map F.lift) := by
  obtain ⟨x,h⟩ := g
  exact ⟨liftO x,fun j => liftOEq (h j)⟩
theorem Context.number (g : Context env G) :
    Context env (fun j => (G j).map F.liftN) := by
  obtain ⟨x,h⟩ := g
  exact ⟨liftN x,fun j => liftNEq (h j)⟩
theorem Context.const (env : I → Fin n → Nat) (Γ : Ctx) :
    Context env (fun _ => Γ) := ⟨.numeral (ctxCode Γ),fun _ => numeralEval _ _⟩

namespace UniformTree
theorem keep (g : Context env H) (a : UniformTree env U) :
    UniformTree env (fun j => .keep (H j) (U j)) := by
  intro G h
  obtain ⟨l,e⟩ := a g
  obtain ⟨x,p⟩ := h
  obtain ⟨y,q⟩ := g
  exact ⟨BinderCode.keep x y l, fun j => keepEq (p j) (q j) (e j)⟩
theorem twoChild (s : Nat) (o : Program 2) (C D : F) (a : UniformTree env U)
    (b : UniformTree env V) (T : I → Tree)
    (h : ∀ j Γ, addr (T j) Γ = Lowering.cellP s o (Source.Quote.contextP Γ)
      (addr (U j) (C :: Γ)) (addr (V j) (D :: Γ))) : UniformTree env T := by
  intro G g
  obtain ⟨l,p⟩ := a (g.add C)
  obtain ⟨r,q⟩ := b (g.add D)
  obtain ⟨x,u⟩ := g
  refine ⟨cell s (.numeral (program o)) x l r,fun j => ?_⟩
  rw [h]
  exact cellEq s (numeralEval _ _) (u j) (p j) (q j)
theorem cut (C : F) (a : UniformTree env U) (b : UniformTree env V) :
    UniformTree env (fun j => .cut C (U j) (V j)) :=
  twoChild 3 (Lowering.fixed 2 (Source.Quote.form C)) C C.neg a b _ (fun _ _ => rfl)
theorem split (C D : F) (a : UniformTree env U) (b : UniformTree env V) :
    UniformTree env (fun j => .split C D (U j) (V j)) :=
  twoChild 2 (Lowering.fixed 4 (Source.Quote.mk (Source.Quote.form C) (Source.Quote.form D)))
    C.neg D.neg a b _ (fun _ _ => rfl)

theorem singleChild (o : Program 2) (f : Ctx → Ctx)
    (g : ∀ {G}, Context env G → Context env (fun j => f (G j)))
    (a : UniformTree env U) (T : I → Tree)
    (h : ∀ j Γ, addr (T j) Γ = Lowering.cellP 1 o (Source.Quote.contextP Γ)
      (addr (U j) (f Γ)) (Source.Quote.lit 0)) : UniformTree env T := by
  intro G z
  obtain ⟨l,p⟩ := a (g z)
  obtain ⟨x,u⟩ := z
  refine ⟨cell 1 (.numeral (program o)) x l AddressCode.nil,fun j => ?_⟩
  rw [h]
  exact cellEq 1 (numeralEval _ _) (u j) (p j) (numeralEval _ _)
open Source.Quote (form mk num lit)
theorem unpack (C D : F) (a : UniformTree env U) :
    UniformTree env (fun j => .unpack C D (U j)) :=
  singleChild (Lowering.fixed 3 (mk (form C) (form D))) (fun Γ => C :: D :: Γ)
    (fun z => (z.add D).add C) a _ (fun _ _ => rfl)
theorem doubleNeg (C : F) (a : UniformTree env U) :
    UniformTree env (fun j => .doubleNeg C (U j)) :=
  singleChild (Lowering.fixed 5 (form C)) (fun Γ => C :: Γ)
    (fun z => z.add C) a _ (fun _ _ => rfl)
theorem witness (C : F) (a : UniformTree env U) :
    UniformTree env (fun j => .witness C (U j)) :=
  singleChild (Lowering.fixed 6 (form C)) (fun Γ => C :: Γ.map F.lift)
    (fun z => z.object.add C) a _ (fun _ _ => rfl)
theorem witnessN (C : F) (a : UniformTree env U) :
    UniformTree env (fun j => .witnessN C (U j)) :=
  singleChild (Lowering.fixed 8 (form C)) (fun Γ => C :: Γ.map F.liftN)
    (fun z => z.number.add C) a _ (fun _ _ => rfl)
theorem instanceAt (C : F) (k : Nat) (a : UniformTree env U) :
    UniformTree env (fun j => .instanceAt C k (U j)) :=
  singleChild (Lowering.fixed 7 (mk (form C) (lit k))) (fun Γ => (C.inst k).neg :: Γ)
    (fun z => z.add _) a _ (fun _ _ => rfl)
theorem instanceN (C : F) (i : Num) (a : UniformTree env U) :
    UniformTree env (fun j => .instanceN C i (U j)) :=
  singleChild (Lowering.fixed 9 (mk (form C) (num i))) (fun Γ => (C.instN i).neg :: Γ)
    (fun z => z.add _) a _ (fun _ _ => rfl)
theorem terminal (env : I → Fin n → Nat) (t : Tree)
    (h : ∀ Γ, addr t Γ = Lowering.cellP 0 (Source.Quote.op t) (Source.Quote.contextP Γ)
      (lit 0) (lit 0)) : UniformTree env (fun _ => t) := by
  intro G g
  obtain ⟨x,e⟩ := g
  exact ⟨leaf t x,fun j => (leafEq t (e j)).trans (congrArg program (h _).symm)⟩

theorem constant (env : I → Fin n → Nat) (t : Tree) :
    UniformTree env (fun _ => t) := by
  induction t with
  | keep Δ _ a => exact keep (Context.const env Δ) a
  | cut C _ _ a b => exact cut C a b
  | split C D _ _ a b => exact split C D a b
  | unpack C D _ a => exact unpack C D a
  | doubleNeg C _ a => exact doubleNeg C a
  | witness C _ a => exact witness C a
  | witnessN C _ a => exact witnessN C a
  | instanceAt C k _ a => exact instanceAt C k a
  | instanceN C i _ a => exact instanceN C i a
  | _ => exact terminal env _ (fun _ => rfl)
end UniformTree
end TimeTravelZF.Arithmetic.Certificate.Varying