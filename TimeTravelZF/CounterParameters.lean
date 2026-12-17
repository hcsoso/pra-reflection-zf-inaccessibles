import TimeTravelZF.CounterBind
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

variable {g q b : Term n}

/-- The body and context after peeling the supplied numeral binders.
The new body is the second entry, below the numeral predicate. -/
structure Focus (n : Nat) where
  depth : Term n
  context : Term n
  body : Term n

structure Ready (Δ : List (Formula n)) (f : Focus n) where
  scope : Proof Δ (inScope f.depth f.context)
  mem : Proof Δ (present f.context f.body)

def descend (d g x y : Term n) : Focus n :=
  ⟨.unary .succ d, inside x y g, y⟩

def nextReady (h : Ready Δ ⟨d,g,block x y⟩) : Ready Δ (descend d g x y) :=
  ⟨insideScope h.scope h.mem, presentTail _ (presentHead _ _)⟩

def atBody (a : Term n) : List (Term n) → Term n → Term n → Focus n
  | [], d, g => ⟨d,g,a⟩
  | x :: xs, d, g =>
    atBody a xs (.unary .succ d) (inside (.unary numeralZF x) (bindRev a xs) g)

def bodyReady (a : Term n) : (xs : List (Term n)) → {d g : Term n} →
    Ready Δ ⟨d,g,bindRev a xs⟩ → Ready Δ (atBody a xs d g)
  | [], _, _, h => h
  | x :: xs, _, _, h =>
    bodyReady a xs (nextReady (x := .unary numeralZF x) (y := bindRev a xs) h)

def instructions (a q : Term n) : List (Term n) → Term n
  | [] => q
  | x :: xs => openCode (.unary numeralZF x) (bindRev a xs) (instructions a q xs)

def lengthAt (t : Term n) : List (Term n) → Term n
  | [] => t
  | _ :: xs => .unary .succ (.unary .succ (lengthAt t xs))

def closing (f : Focus n) (q b t : Term n) := segment q f.depth f.context b t

def peel (a q b t : Term n) : (xs : List (Term n)) → {d g : Term n} →
    Ready Δ ⟨d,g,bindRev a xs⟩ →
    Proof Δ (closing (atBody a xs d g) q b t) →
    Proof Δ (segment (instructions a q xs) d g b (lengthAt t xs))
  | [], _, _, _, sub => sub
  | x :: xs, _, _, h, sub =>
    openBlock (x := .unary numeralZF x) (y := bindRev a xs) h.scope h.mem
      (peel a q b t xs (nextReady (x := .unary numeralZF x) (y := bindRev a xs) h) sub)

def opened (a : Term n) (xs : List (Term n)) (g : Term n) :=
  atBody a xs .one (inside omegaCode (bindRev a xs) g)

def openingScript (a q : Term n) (xs : List (Term n)) :=
  openCode omegaCode (bindRev a xs) (instructions a q xs)

def openingLength (t : Term n) (xs : List (Term n)) :=
  Term.unary .succ (.unary .succ (lengthAt t xs))

/-- All parameters are arbitrary terms. The continuation sees the
translated matrix, and the stack below this frame stays intact. -/
def openSentence (xs : List (Term n)) (h : Ready Δ ⟨.zero,g,block omegaCode (bindRev a xs)⟩)
    (sub : Ready Δ (opened a xs g) → Proof Δ (closing (opened a xs g) q b t)) :
    Proof Δ (segment (openingScript a q xs) .zero g b (openingLength t xs)) := by
  have w := nextReady (x := omegaCode) (y := bindRev a xs) h
  have m := bodyReady a xs w
  exact openBlock h.scope h.mem (peel a q b t xs w (sub m))

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
