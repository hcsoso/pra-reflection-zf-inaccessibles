import TimeTravelZF.CertificatePathEqualLink

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Logic
open Translation (split)
variable {e : Term n} {back : Bool}

def testLess (a b : Term n) := Formula.neg (.eq (.binary .sub b a) .zero)

def lessLaw : Proof (n := 4) [] (.imp (.eq (.var 0) (.var 1))
    (.imp (.eq (.var 2) (.var 3))
      (.imp (testLess (.var 0) (.var 2)) (testLess (.var 1) (.var 3))))) := by
  let Γ : List (Formula 4) := [.eq (.binary .sub (.var 3) (.var 1)) .zero,
    testLess (.var 0) (.var 2), .eq (.var 2) (.var 3), .eq (.var 0) (.var 1)]
  have l : Proof Γ (.eq (.var 0) (.var 1)) := .logical (.premise (.succ (.succ (.succ .zero))))
  have r : Proof Γ (.eq (.var 2) (.var 3)) := .logical (.premise (.succ (.succ .zero)))
  have h : Proof Γ (testLess (.var 0) (.var 2)) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (.impIntro (.impIntro
    (h.impElim ((mapTwo .sub r l).eqTrans (.logical (.premise .zero)))))))

def less (x y : Term n) := Assembly.neg (equals (bin (program .sub) y x) zeroCode)

def lessOk (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y)) :
    Proof Δ (well w (less x y)) :=
  negOk (equalsOk (appTwo .sub r l) (literalOk _))

def rawLess (x y z : Term n) := Assembly.neg (equals (bin (program .sub) y x) z)

def normalizeLess (x y : Term n) (h : Proof Δ (.eq z zeroCode)) :
    Proof Δ (.eq (rawLess x y z) (less x y)) :=
  pairMove 3 (pairMove 1 (.refl _) h) (.refl _)

def lessLink (ctx : Proof Δ (envOk w g)) (l : Equality Δ w g x y) (r : Equality Δ w g u v) :
    Link Δ w g (less x u) (less y v) := by
  let σ := direct (four x y u v)
  have valid : ∀ i, Proof Δ (expression w (four x y u v i)) := by
    intro i
    exact Fin.cases l.left (Fin.cases l.right (Fin.cases r.left
      (Fin.cases r.right (fun k => Fin.elim0 k)))) i
  have a := Template.Standard.applyFixed (directValid valid) (fromEnv ctx) lessLaw
  have zero := Template.Standard.zero (Δ := Δ) σ
  have b := a.cast (pairMove 3 (.refl (equals x y)) (pairMove 3 (.refl (equals u v))
    (pairMove 3 (normalizeLess x u zero) (normalizeLess y v zero))))
  have s := lessOk l.left r.left
  have t := lessOk l.right r.right
  have z := arrowOk s t
  have mid := arrowOk (equalsOk r.left r.right) z
  exact ⟨s,t,⟨_,applyRow ctx z (applyRow ctx mid b.check l.proof.check) r.proof.check⟩⟩

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path