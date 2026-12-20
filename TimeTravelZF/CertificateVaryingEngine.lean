import TimeTravelZF.CertificateVaryingChild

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

structure Engine where
  free : Term 3
  nil : Term 3
  unary : Term 3
  down : Term 1
  left : Term 1
  right : Term 1
  binary : Term 3

def Engine.rules (e : Engine) : Rules where
  degree := Test.term (route .zero .zero .one (.numeral 2))
  left := Test.term (route .zero .zero e.down e.left)
  right := Test.term e.right
  merge := Test.term (route e.free e.nil e.unary e.binary)

namespace Engine
variable {i : Nat} {t v : Num}

theorem select0 {r : Nat} {σ : Fin (r+1) → Nat} {a b c e : Term (r+1)}
    (h : eval σ (.var 0) = input d o p (.var i) Γ) :
    eval σ (route a b c e) = eval σ a := by
  rw [Descend.route]
  simp only [Traversal.select,firstEval,h,input,Signed.Term.code,fstNode,↓reduceIte]

theorem select1 {r : Nat} {σ : Fin (r+1) → Nat} {a b c e : Term (r+1)}
    (h : eval σ (.var 0) = input d o p .zero Γ) :
    eval σ (route a b c e) = eval σ b := by
  rw [Descend.route]
  simp only [Traversal.select,firstEval,predEval,h,input,Signed.Term.code,fstNode,
    Nat.reduceSub,reduceCtorEq,↓reduceIte]

theorem select2 {r : Nat} {σ : Fin (r+1) → Nat} {a b c e : Term (r+1)}
    (h : eval σ (.var 0) = input d o p (.succ t) Γ) :
    eval σ (route a b c e) = eval σ c := by
  rw [Descend.route]
  simp only [Traversal.select,firstEval,predEval,h,input,Signed.Term.code,fstNode,
    Nat.reduceSub,reduceCtorEq,↓reduceIte]

theorem select3 {r : Nat} {σ : Fin (r+1) → Nat} {a b c e : Term (r+1)}
    (h : eval σ (.var 0) = input d o p (.add t v) Γ) :
    eval σ (route a b c e) = eval σ e := by
  rw [Descend.route]
  simp only [Traversal.select,firstEval,predEval,h,input,Signed.Term.code,fstNode,
    Nat.reduceSub,reduceCtorEq,↓reduceIte]

theorem select4 {r : Nat} {σ : Fin (r+1) → Nat} {a b c e : Term (r+1)}
    (h : eval σ (.var 0) = input d o p (.mul t v) Γ) :
    eval σ (route a b c e) = eval σ e := by
  rw [Descend.route]
  simp only [Traversal.select,firstEval,predEval,h,input,Signed.Term.code,fstNode,
    Nat.reduceSub,reduceCtorEq,↓reduceIte]

variable (e : Engine) (d : Bool) (o p : Nat) (Γ : Ctx)

theorem degree0 : call e.rules.degree (input d o p (.var i) Γ) = 0 := by
  unfold rules
  dsimp only
  rw [evalCall,select0 (sEq (input d o p (.var i) Γ))]
  rfl
theorem merge0 (a b : Nat) : e.rules.result (input d o p (.var i) Γ) a b =
    eval (three (input d o p (.var i) Γ) a b) e.free := by
  unfold Traversal.Rules.result rules
  dsimp only
  rw [evalThree,select0 (tEq (input d o p (.var i) Γ) a b)]

theorem degree1 : call e.rules.degree (input d o p .zero Γ) = 0 := by
  unfold rules
  dsimp only
  rw [evalCall,select1 (sEq (input d o p .zero Γ))]
  rfl
theorem merge1 (a b : Nat) : e.rules.result (input d o p .zero Γ) a b =
    eval (three (input d o p .zero Γ) a b) e.nil := by
  unfold Traversal.Rules.result rules
  dsimp only
  rw [evalThree,select1 (tEq (input d o p .zero Γ) a b)]

theorem degree2 : call e.rules.degree (input d o p (.succ t) Γ) = 1 := by
  unfold rules
  dsimp only
  rw [evalCall,select2 (sEq (input d o p (.succ t) Γ))]
  rfl
theorem merge2 (a b : Nat) : e.rules.result (input d o p (.succ t) Γ) a b =
    eval (three (input d o p (.succ t) Γ) a b) e.unary := by
  unfold Traversal.Rules.result rules
  dsimp only
  rw [evalThree,select2 (tEq (input d o p (.succ t) Γ) a b)]
theorem left2 : call e.rules.left (input d o p (.succ t) Γ) =
    eval (single (input d o p (.succ t) Γ)) e.down := by
  unfold rules
  dsimp only
  rw [evalCall,select2 (sEq (input d o p (.succ t) Γ))]

theorem degree3 : call e.rules.degree (input d o p (.add t v) Γ) = 2 := by
  unfold rules
  dsimp only
  rw [evalCall,select3 (sEq (input d o p (.add t v) Γ))]
  rfl
theorem merge3 (a b : Nat) : e.rules.result (input d o p (.add t v) Γ) a b =
    eval (three (input d o p (.add t v) Γ) a b) e.binary := by
  unfold Traversal.Rules.result rules
  dsimp only
  rw [evalThree,select3 (tEq (input d o p (.add t v) Γ) a b)]
theorem left3 : call e.rules.left (input d o p (.add t v) Γ) =
    eval (single (input d o p (.add t v) Γ)) e.left := by
  unfold rules
  dsimp only
  rw [evalCall,select3 (sEq (input d o p (.add t v) Γ))]

theorem degree4 : call e.rules.degree (input d o p (.mul t v) Γ) = 2 := by
  unfold rules
  dsimp only
  rw [evalCall,select4 (sEq (input d o p (.mul t v) Γ))]
  rfl
theorem merge4 (a b : Nat) : e.rules.result (input d o p (.mul t v) Γ) a b =
    eval (three (input d o p (.mul t v) Γ) a b) e.binary := by
  unfold Traversal.Rules.result rules
  dsimp only
  rw [evalThree,select4 (tEq (input d o p (.mul t v) Γ) a b)]
theorem left4 : call e.rules.left (input d o p (.mul t v) Γ) =
    eval (single (input d o p (.mul t v) Γ)) e.left := by
  unfold rules
  dsimp only
  rw [evalCall,select4 (sEq (input d o p (.mul t v) Γ))]
end Engine

def Runs (f : Rules) (d : Bool) (p o : Nat) (q : Num) (Γ : Ctx) (u : Tree) :=
  f.Complete q.code (input d o p q Γ) (program (addr u Γ))

structure Both (f : Rules) (t : Num) : Prop where
  read : ∀ {p n m k o : Nat} {Γ : Ctx}, p ≤ 1 → 2 ≤ o →
    ∀ (h : Inputs n m k o Signed.Term.var Γ) (ht : t.arity ≤ k) (hp : p < n)
      (a : ArithTransfer.value o p t ∈ Γ) (b : (represents (subTerm Signed.Term.var t) p).neg ∈ Γ),
      Runs f false p o t Γ (((terms t).read h ht hp a b).erase)
  give : ∀ {p n m k o : Nat} {Γ : Ctx}, p ≤ 1 → 2 ≤ o →
    ∀ (h : Inputs n m k o Signed.Term.var Γ) (ht : t.arity ≤ k) (hp : p < n)
      (a : represents (subTerm Signed.Term.var t) p ∈ Γ) (b : (ArithTransfer.value o p t).neg ∈ Γ),
      Runs f true p o t Γ (((terms t).give h ht hp a b).erase)

structure Sound (e : Engine) : Prop where
  variables : ∀ p, p ≤ 1 → ∀ i, Leaf e.free p (.var i)
  zeros : ∀ p, p ≤ 1 → Leaf e.nil p .zero
  unary : ∀ p, p ≤ 1 → Next.Wrap e.unary p
  down : ∀ p, p ≤ 1 → ∀ d, Goes e.down p d

namespace Sound
variable {e : Engine}

theorem arg (s : Sound e) (i : Nat) : Both e.rules (.var i) := by
  constructor
  · intro p n m k o Γ h _ data ht hp a b
    refine Traversal.Rules.leaf (e.degree0 false o p Γ) ?_
    rw [e.merge0]
    exact (s.variables p h i).read data ht hp a b 0 0
  · intro p n m k o Γ h _ data ht hp a b
    refine Traversal.Rules.leaf (e.degree0 true o p Γ) ?_
    rw [e.merge0]
    exact (s.variables p h i).give data ht hp a b 0 0

theorem zero (s : Sound e) : Both e.rules .zero := by
  constructor
  · intro p n m k o Γ h _ data ht hp a b
    refine Traversal.Rules.leaf (e.degree1 false o p Γ) ?_
    rw [e.merge1]
    exact (s.zeros p h).read data ht hp a b 0 0
  · intro p n m k o Γ h _ data ht hp a b
    refine Traversal.Rules.leaf (e.degree1 true o p Γ) ?_
    rw [e.merge1]
    exact (s.zeros p h).give data ht hp a b 0 0

theorem succ (s : Sound e) (child : Both e.rules q) : Both e.rules (.succ q) := by
  constructor
  · intro p n m k o Γ h lo data ht hp a b
    let sub := (((data.shift.cons (Rows.successor (p+1) 0)).cons (ArithTransfer.value (o+1) 0 q)).cons
      (represents (subTerm Signed.Term.var q) 0).neg)
    let j : Next p false := ⟨n,m,o,q,Γ,lo,data.termWidth q ht,hp,a,b,
      (terms q).read sub ht (Nat.succ_pos _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (List.mem_cons_self ..)⟩
    refine Traversal.Rules.unary (a := j.child) (e.degree2 false o p Γ) (small 2 q.code) ?_ ?_
    · rw [e.left2,s.down p h _ _ _ _ lo]
      exact child.read (by decide : 0 ≤ 1) (Nat.le.step lo) sub ht (Nat.succ_pos _)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    · rw [e.merge2]
      exact (s.unary p h).readEq j
  · intro p n m k o Γ h lo data ht hp a b
    let sub := ((data.shift.cons (represents (subTerm Signed.Term.var q) 0)).cons (ArithTransfer.value (o+1) 0 q).neg)
    let j : Next p true := ⟨n,m,o,q,Γ,lo,data.termWidth q ht,hp,a,b,
      (terms q).give sub ht (Nat.succ_pos _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (List.mem_cons_self ..)⟩
    refine Traversal.Rules.unary (a := j.child) (e.degree2 true o p Γ) (small 2 q.code) ?_ ?_
    · rw [e.left2,s.down p h _ _ _ _ lo]
      exact child.give (by decide : 0 ≤ 1) (Nat.le.step lo) sub ht (Nat.succ_pos _)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    · rw [e.merge2]
      exact (s.unary p h).giveEq j
end Sound

theorem engine (l r : Term 1) (b : Term 3) :
    ∃ e : Engine, Sound e ∧ e.left = l ∧ e.right = r ∧ e.binary = b := by
  obtain ⟨x,a⟩ := variableLeaf
  obtain ⟨y,c⟩ := zeroLeaf
  obtain ⟨z,d⟩ := Next.generate
  obtain ⟨u,h⟩ := stepCode
  exact ⟨⟨x,y,z,u,l,r,b⟩,⟨a,c,d,h⟩,rfl,rfl,rfl⟩

end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying