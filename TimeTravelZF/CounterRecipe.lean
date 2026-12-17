import TimeTravelZF.CounterSupply
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Template
open Rename
variable {m : Nat} {ρ u v : Rename.Slots n} {g b q r k : Term n}

variable {Γ : List Pattern} {A B : Pattern}
namespace Recipe

def arbitrary (sub : Recipe ρ (extend v) (m+1) (Γ.map Pattern.lift)) :
    Recipe ρ v m Γ where
  program := TreeScan.push (.numeral 4) sub.program
  cost := .unary .succ sub.cost
  run b cover sc h := fresh (sub.run b cover.more (liftScope sc) h.move)

def unpackAt (mem : A.conj B ∈ Γ) (sub : Recipe ρ v m (A :: B :: Γ)) :
    Recipe ρ v m Γ where
  program := Numerals.unpackCode (Pattern.code ρ v A) (Pattern.code ρ v B) sub.program
  cost := .unary .succ sub.cost
  run b cover sc h :=
    unpack sc (h.get mem) (sub.run b cover (Numerals.bothScope sc (h.get mem)) ((h.add B).add A))

def splitAt (mem : (A.conj B).neg ∈ Γ)
    (left : Recipe ρ v m (A.neg :: Γ)) (right : Recipe ρ v m (B.neg :: Γ)) :
    Recipe ρ v m Γ where
  program := splitCode (Pattern.code ρ v A) (Pattern.code ρ v B) left.program right.program
  cost := .unary .succ (.binary .add left.cost right.cost)
  run b cover sc h := by
    have parts := joinScope (strip sc (h.get mem))
    exact splitNeg sc (h.get mem)
      (left.run _ cover (scopeCons (negateFit (.conjLeft parts)) sc) (h.add A.neg))
      (right.run b cover (scopeCons (negateFit (.conjRight parts)) sc) (h.add B.neg))

def witnessAt (mem : A.ex ∈ Γ)
    (sub : Recipe ρ (extend v) (m+1) (A :: Γ.map Pattern.lift)) :
    Recipe ρ v m Γ where
  program := TreeScan.push (.numeral 7) (.binary .pairCode (Pattern.code ρ (extend v) A) sub.program)
  cost := .unary .succ sub.cost
  run b cover sc h :=
    witness sc (h.get mem) (sub.run b cover.more
      (scopeCons (existsScope (memberScope sc (h.get mem))) (liftScope sc)) (h.move.add A))

def instanceAt (x : Nat) (lt : x < m) (mem : A.ex.neg ∈ Γ)
    (sub : Recipe ρ v m ((A.plug x).neg :: Γ)) : Recipe ρ v m Γ where
  program := instCode (Pattern.code ρ (extend v) A) (v x) sub.program
  cost := .unary .succ sub.cost
  run {D} {_ _} b cover sc h := by
    have eq := Pattern.pluggedCode (Δ := D) ρ v A x
    exact useAt sc (h.get mem) (cover x lt) eq
      (sub.run b cover (useScope sc (h.get mem) (cover x lt) eq) (h.add (A.plug x).neg))

def doubleAt (mem : A.neg.neg ∈ Γ) (sub : Recipe ρ v m (A :: Γ)) : Recipe ρ v m Γ where
  program := forceCode (Pattern.code ρ v A) sub.program
  cost := .unary .succ sub.cost
  run b cover sc h :=
    double sc (h.get mem) (sub.run b cover
      (scopeCons (liveEq (negScope _ _) (strip sc (h.get mem))) sc) (h.add A))

def cutAt (fit : A.width ≤ m) (left : Recipe ρ v m (A :: Γ))
    (right : Recipe ρ v m (A.neg :: Γ)) : Recipe ρ v m Γ where
  program := Counter.join (Pattern.code ρ v A) left.program right.program
  cost := .unary .succ (.binary .add left.cost right.cost)
  run b cover sc h := by
    have good := Pattern.scope ρ A fit cover
    exact cut good (left.run _ cover (scopeCons good sc) (h.add A))
      (right.run b cover (scopeCons (negateFit good) sc) (h.add A.neg))

end Recipe

/-- These are derivations in the finite template language. Value
atoms need no extra logical rules or axiom instances. -/
inductive Derives : Nat → List Pattern → Type where
  | clash {m : Nat} {Γ : List Pattern} (A : Pattern) : A ∈ Γ → A.neg ∈ Γ → Derives m Γ
  | refl {m : Nat} {Γ : List Pattern} (x : Nat) : Pattern.neg (.eq x x) ∈ Γ → Derives m Γ
  | replace {m : Nat} {Γ : List Pattern} (x y : Nat) (A : Pattern) :
      A.width ≤ m+1 → Pattern.eq x y ∈ Γ → A.plug x ∈ Γ → (A.plug y).neg ∈ Γ → Derives m Γ
  | ax {m : Nat} {Γ : List Pattern} (I : ZF.AxiomInstance) :
      I.WellScoped → (Pattern.ofZF I.formula).neg ∈ Γ → Derives m Γ
  | arbitrary {m : Nat} {Γ : List Pattern} : Derives (m+1) (Γ.map Pattern.lift) → Derives m Γ
  | unpack {m : Nat} {Γ : List Pattern} (A B : Pattern) :
      A.conj B ∈ Γ → Derives m (A :: B :: Γ) → Derives m Γ
  | split {m : Nat} {Γ : List Pattern} (A B : Pattern) :
      (A.conj B).neg ∈ Γ → Derives m (A.neg :: Γ) → Derives m (B.neg :: Γ) → Derives m Γ
  | witness {m : Nat} {Γ : List Pattern} (A : Pattern) :
      A.ex ∈ Γ → Derives (m+1) (A :: Γ.map Pattern.lift) → Derives m Γ
  | instanceAt {m : Nat} {Γ : List Pattern} (A : Pattern) (x : Nat) :
      x < m → A.ex.neg ∈ Γ → Derives m ((A.plug x).neg :: Γ) → Derives m Γ
  | doubleNeg {m : Nat} {Γ : List Pattern} (A : Pattern) :
      A.neg.neg ∈ Γ → Derives m (A :: Γ) → Derives m Γ
  | cut {m : Nat} {Γ : List Pattern} (A : Pattern) :
      A.width ≤ m → Derives m (A :: Γ) → Derives m (A.neg :: Γ) → Derives m Γ

def Derives.compile (ρ : Rename.Slots n) : {m : Nat} → {Γ : List Pattern} →
    Derives m Γ → (v : Rename.Slots n) → Recipe ρ v m Γ
  | _, _, .clash _ yes no, _ => .clashAt yes no
  | _, _, .refl x no, _ => .reflAt x no
  | _, _, .replace x y _ sc e yes no, _ => .replace x y sc e yes no
  | _, _, .ax I ok no, _ => .axAt I ok no
  | _, _, .arbitrary sub, v => .arbitrary (sub.compile ρ (extend v))
  | _, _, .unpack _ _ h sub, v => .unpackAt h (sub.compile ρ v)
  | _, _, .split _ _ h l r, v => .splitAt h (l.compile ρ v) (r.compile ρ v)
  | _, _, .witness _ h sub, v => .witnessAt h (sub.compile ρ (extend v))
  | _, _, .instanceAt _ x lt h sub, v => .instanceAt x lt h (sub.compile ρ v)
  | _, _, .doubleNeg _ h sub, v => .doubleAt h (sub.compile ρ v)
  | _, _, .cut _ fit l r, v => .cutAt fit (l.compile ρ v) (r.compile ρ v)

end Template

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
