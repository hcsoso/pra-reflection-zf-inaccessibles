import TimeTravelZF.CloseInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Close
open Script.Scan Lowering Single ZF.Bisimulation
open Source.Schema (single wrap addBinder universal advance repeatP)
open Source.Matrix (cons flipP witnessP)
open Source.Clause (renderP)

variable {q : Program 3} {a i k d g l x y : Term n}

open Program.Schema

def sep : Program 1 :=
  exP (allP (iffP (memP 0 1) (conjP (memP 0 2) (matrix sepIndex))))

def rep : Program 1 :=
  let witness := matrix (repIndex 1 0 1)
  let competitor := matrix (repIndex 2 0 2)
  let output := matrix (repIndex 0 1 2)
  let premise := allP (impP (memP 0 1)
    (exP (conjP witness (allP (impP competitor (eqP 0 1))))))
  let image := exP (allP (iffP (memP 0 1) (exP (conjP (memP 0 3) output))))
  impP premise image

def outer (p : Program 1) := Source.Schema.templateOf (allP p)
def inner (p : Program 1) := Source.Schema.base (outer p)

def outerEq (p : Program 1) (a k : Term n) :
    Proof Δ (.eq (.binary (outer p) a k) (allCode (.unary p a))) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases k Fin.elim0)
  let v : Fin 1 → Term n := Fin.cases a Fin.elim0
  have h : Proof Δ (.eq (.app p v) (.unary p a)) := .refl _
  exact (unaryComp (allP p) (.proj 0) xs (.equation (.proj 0 xs))).eqTrans
    (fixedEq 2 (fixedEq 4 (fixedEq 2 h)))

def innerEq (p : Program 1) (a k : Term n) :
    Proof Δ (.eq (.binary (inner p) a k) (.unary p a)) := by
  have u := (moreEq (outerEq (Δ := Δ) p a k)).eqTrans (tailEq _ _)
  have v := (moreEq u).eqTrans (tailEq _ _)
  exact (moreEq v).eqTrans (tailEq _ _)

def baseStep (paths : Paths q) (p : Program 1) (f : Program 2) (a k : Term n)
    (h : Proof Δ (valid q (.unary p a) (.binary f a k) (.unary .succ k))) :
    Proof Δ (valid q (.binary (outer p) a k) (.binary (addBinder (inner p) f) a k) k) := by
  have sc := Proof.conjLeft h
  have e := binder paths (innerEq p a k) (f := f) (.refl _) sc (.conjRight h)
  exact move (outerEq p a k).symmEq (.refl _) (.refl _) (.conjIntro (allScope sc) e)

def family (paths : Paths q) (p : Program 1) (f : Program 2) (a k g : Term n)
    (h : Proof Δ (valid q (.unary p a) (.binary f a k) (.unary .succ k)))
    (mem : Proof Δ (present g (negCode (closed k (.unary (allP p) a))))) :
    Proof Δ (rawAt q (.binary (Source.Schema.family (allP p) f) (.binary .pairCode k a) g)
      (translated g)) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases k Fin.elim0)
  have e : Proof Δ (.eq (.binary (outer p) a k) (.unary (allP p) a)) :=
    unaryComp (allP p) (.proj 0) xs (.equation (.proj 0 xs))
  exact assemble paths (outer p) (addBinder (inner p) f) a k g (baseStep paths p f a k h)
    (memTransport (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo closeCode (.refl _) e)) mem)

structure Bases (q : Program 3) where
  separation : ∀ {m : Nat} {Γ : List (Formula m)} (k a : Term m),
    Proof Γ (fitsAt (Ax.limit 7 k) a) →
    Proof Γ (valid q (.unary sep a) (.binary Source.Family.separationBase a k) (.unary .succ k))
  replacement : ∀ {m : Nat} {Γ : List (Formula m)} (k a : Term m),
    Proof Γ (fitsAt (Ax.limit 8 k) a) →
    Proof Γ (valid q (.unary rep a) (.binary Source.replacementBase a k) (.unary .succ k))

def schemas (paths : Paths q) (bases : Bases q) : Ax.Schemas q where
  separation := ⟨fun _ g k a _ sc mem => family paths sep Source.Family.separationBase a k g
    (bases.separation k a sc) mem⟩
  replacement := ⟨fun _ g k a _ sc mem => family paths rep Source.replacementBase a k g
    (bases.replacement k a sc) mem⟩

def checker (extra : Program 3) := Ax.withBooks (eitherP Single.rule extra)

def paths (extra : Program 3) : Paths (checker extra) :=
  ⟨Ax.remaining (.first .here),logicalMore (.first .here),logicalCut _,logicalClash _⟩

def more {p extra : Program 3} (h : Includes p extra) : Includes p (checker extra) :=
  Ax.remaining (.second h)

def rowsFromBases {extra : Program 3} (bases : Bases (checker extra))
    (substitution : Constructor 2 (.zero 3) (normalized (checker extra))) :
    rows (checker extra) :=
  Ax.assemble (extra := eitherP Single.rule extra) (schemas (paths extra) bases) substitution

end TreeScan.Close
end TimeTravelZF.Aux.Replay.Numeric.Internal
