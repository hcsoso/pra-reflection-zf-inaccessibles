import TimeTravelZF.BoundaryScanner
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement Lowering
variable {n : Nat} {Δ : List (Formula n)} {p a g t b x y l r : Term n}

variable {m k : Nat} {xs : Fin m → Term n} {U V G L R : Program m}

def constantP (m : Nat) (u : Program 2) := u.apply₂ (.zero m) (.zero m)
def assP (m k : Nat) := constantP m (Source.Quote.form (assumption k))
def baseP (m k : Nat) := nodeCode.apply₂
  (constantP m (Source.Quote.form (Boundary.hypothesis k))) (.zero m)
def rightP (m k : Nat) := lowerCode.apply₁ (constantP m (bookProgram k))
def keepP (U G L : Program m) := cellP 1 (Lowering.fixed 1 U) G L (.zero m)

def refutationCut (k : Nat) : Program 1 :=
  let A := assP 1 k
  let G := baseP 1 k
  cutP A G (keepP (nodeCode.apply₂ A (.zero 1)) (nodeCode.apply₂ A G) (refutation (k+1)))
    (rightP 1 k)

def proofCut (k : Nat) : Program 2 :=
  let A := assP 2 k
  let H := baseP 2 k
  let D := Lowering.fixed 8 ((Source.render ZF.Bisimulation.templates).apply₁ (.proj 1 : Program 2))
  let G := nodeCode.apply₂ D H
  let U := nodeCode.apply₂ D (nodeCode.apply₂ A (.zero 2))
  let V := nodeCode.apply₂ (Lowering.fixed 8 A) H
  cutP A G (keepP U (nodeCode.apply₂ A G) (proofTree (k+1)))
    (keepP V (nodeCode.apply₂ (Lowering.fixed 8 A) G) (rightP 2 k))

def constPAt (u : Program 2) (xs : Fin m → Term n) :
    Proof Δ (.eq (.app (constantP m u) xs) (.binary u .zero .zero)) :=
  binaryComp _ _ _ xs (.equation (.zero xs)) (.equation (.zero xs))

def baseAt (k : Nat) (xs : Fin m → Term n) :
    Proof Δ (.eq (.app (baseP m k) xs) (base k)) :=
  binaryComp .nodeCode _ _ xs (constPAt _ xs) (.equation (.zero xs))

def rightAt (k : Nat) (xs : Fin m → Term n) :
    Proof Δ (.eq (.app (rightP m k) xs) (bookRoot k)) :=
  unaryComp lowerCode _ xs (constPAt _ xs)

def keepAt (hu : Proof Δ (.eq (.app U xs) a)) (hg : Proof Δ (.eq (.app G xs) g))
    (hl : Proof Δ (.eq (.app L xs) l)) :
    Proof Δ (.eq (.app (keepP U G L) xs) (unaryCell 1 a g l)) :=
  buildCell 1 (fixedEq 1 hu) hg hl (.equation (.zero xs))

def joinAt (hg : Proof Δ (.eq (.app G xs) g))
    (hl : Proof Δ (.eq (.app L xs) l)) (hr : Proof Δ (.eq (.app R xs) r))
    (left : Proof Δ (checked k l (push (asserted k) g)))
    (right : Proof Δ (checked k r (deniedCtx (asserted k) g))) :
    Proof Δ (checked k (.app (cutP (assP m k) G L R) xs) g) := by
  have e := buildCell 3 (fixedEq 2 (constPAt (Δ := Δ) (Source.Quote.form (assumption k)) xs)) hg hl hr
  have h := join left right
  exact .conjIntro (transport e (.refl _) (.conjLeft h))
    (WidthScan.change e.symmEq (.refl _) (.conjRight h))

def bookValid (k : Nat) : Proof Δ (checked k (bookRoot k) (bookContext k)) :=
  .conjIntro (bookChecked k) (rootWidth k)

end TimeTravelZF.Inaccessible.Theory.Compile
