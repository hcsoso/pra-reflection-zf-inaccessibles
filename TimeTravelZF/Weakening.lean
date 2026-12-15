import TimeTravelZF.Arithmetic

/-! An arithmetic case split adds a new hypothesis. Existing deductions
remain usable under it, including deductions that themselves use induction
or introduce eigenvariables. -/

-- Adapted from PRAContextEmbedding at the revision recorded in Arithmetic.lean.
set_option autoImplicit true

namespace TimeTravelZF.Arithmetic.PRA
open PRLogic

inductive Embedding {α : Type} : List α → List α → Type where
  | empty : Embedding [] []
  | keep (a : α) : Embedding xs ys → Embedding (a :: xs) (a :: ys)
  | skip (a : α) : Embedding xs ys → Embedding xs (a :: ys)

namespace Embedding

def ident : (xs : List α) → Embedding xs xs
  | [] => .empty
  | a :: xs => .keep a (ident xs)

def map (f : α → β) : Embedding xs ys → Embedding (xs.map f) (ys.map f)
  | .empty => .empty
  | .keep a e => .keep (f a) (e.map f)
  | .skip a e => .skip (f a) (e.map f)

def position {Δ Γ : List (Formula n)} (e : Embedding Δ Γ) {A : Formula n}
    (i : Position Δ A) : Position Γ A :=
  match e, i with
  | .empty, i => nomatch i
  | .skip _ rest, j => .succ (position rest j)
  | .keep _ _, .zero => .zero
  | .keep _ rest, .succ j => .succ (position rest j)

end Embedding

private def embedLogical {Δ : List (Formula n)} {A : Formula n} (d : Derivation Δ A)
    {Γ : List (Formula n)} (e : Embedding Δ Γ) : Derivation Γ A :=
  match d with
  | .premise i => .premise (e.position i)
  | .impIntro u => .impIntro (embedLogical u (.keep _ e))
  | .impElim u v => .impElim (embedLogical u e) (embedLogical v e)
  | .conjLeft u => .conjLeft (embedLogical u e)
  | .conjRight u => .conjRight (embedLogical u e)
  | .allIntro u => .allIntro (embedLogical u (e.map Formula.weaken))
  | .allElim t u => .allElim t (embedLogical u e)
  | .exElim u v => .exElim (embedLogical u e) (embedLogical v (.keep _ (e.map Formula.weaken)))

def embed {Δ : List (Formula n)} {A : Formula n} (d : Proof Δ A)
    {Γ : List (Formula n)} (e : Embedding Δ Γ) : Proof Γ A :=
  match d with
  | .logical h => .logical (embedLogical h e)
  | .equation eq => .equation eq
  | .impIntro u => .impIntro (embed u (.keep _ e))
  | .impElim u v => .impElim (embed u e) (embed v e)
  | .absurd u => .absurd (embed u e)
  | .peirce => .peirce
  | .conjIntro u v => .conjIntro (embed u e) (embed v e)
  | .conjLeft u => .conjLeft (embed u e)
  | .conjRight u => .conjRight (embed u e)
  | .allIntro u => .allIntro (embed u (e.map Formula.weaken))
  | .allElim t u => .allElim t (embed u e)
  | .exIntro t u => .exIntro t (embed u e)
  | .exElim u v => .exElim (embed u e) (embed v (.keep _ (e.map Formula.weaken)))
  | .refl t => .refl t
  | .replace f u v => .replace f (embed u e) (embed v e)
  | .succNotZero x => .succNotZero x
  | .succInj x y => .succInj x y
  | .induction f q u v => .induction f q (embed u e) (embed v (e.map Formula.weaken))

def under {Δ : List (Formula n)} {A : Formula n} (B : Formula n) (d : Proof Δ A) :
    Proof (B :: Δ) A :=
  embed d (.skip B (.ident Δ))

end TimeTravelZF.Arithmetic.PRA
