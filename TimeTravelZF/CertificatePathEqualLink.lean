import TimeTravelZF.CertificatePathScanCorrect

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

def transfer (w g a b p : Term n) :=
  Formula.conj (well w a) (.conj (well w b) (checked p w g (arrow a b)))

structure Link (Δ : List (Formula n)) (w g a b : Term n) where
  left : Proof Δ (well w a)
  right : Proof Δ (well w b)
  proof : Row Δ w g (arrow a b)

def Link.accept (h : Link Δ w g a b) : Proof Δ (transfer w g a b h.proof.code) :=
  .conjIntro h.left (.conjIntro h.right h.proof.check)

def openLink (h : Proof Δ (transfer w g a b p)) : Link Δ w g a b :=
  ⟨h.conjLeft,h.conjRight.conjLeft,⟨p,h.conjRight.conjRight⟩⟩

def retarget (l : Proof Δ (.eq x a)) (r : Proof Δ (.eq y b)) (h : Proof Δ (transfer w g a b p)) :
    Proof Δ (transfer w g x y p) := by
  let v := openLink h
  exact .conjIntro (Translation.moveWell l v.left) (.conjIntro (Translation.moveWell r v.right)
    (v.proof.cast (pairMove 3 l.symmEq r.symmEq)).check)

def recode (e : Proof Δ (.eq q p)) (h : Proof Δ (transfer w g a b p)) : Proof Δ (transfer w g a b q) :=
  .conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft
    ((mapOne (course Base.proofStep) e).eqTrans h.conjRight.conjRight))

def equalLaw : Proof (n := 4) [] (.imp (.eq (.var 0) (.var 1))
    (.imp (.eq (.var 2) (.var 3)) (.imp (.eq (.var 0) (.var 2)) (.eq (.var 1) (.var 3))))) := by
  let Γ : List (Formula 4) := [.eq (.var 0) (.var 2), .eq (.var 2) (.var 3), .eq (.var 0) (.var 1)]
  have l : Proof Γ (.eq (.var 0) (.var 1)) := .logical (.premise (.succ (.succ .zero)))
  have r : Proof Γ (.eq (.var 2) (.var 3)) := .logical (.premise (.succ .zero))
  have h : Proof Γ (.eq (.var 0) (.var 2)) := .logical (.premise .zero)
  exact .impIntro (.impIntro (.impIntro (l.symmEq.eqTrans (h.eqTrans r))))

def equalLink (ctx : Proof Δ (envOk w g)) (l : Equality Δ w g x y) (r : Equality Δ w g u v) :
    Link Δ w g (equals x u) (equals y v) := by
  have valid : ∀ i, Proof Δ (expression w (four x y u v i)) := by
    intro i
    exact Fin.cases l.left (Fin.cases l.right (Fin.cases r.left
      (Fin.cases r.right (fun k => Fin.elim0 k)))) i
  have a := Template.Standard.applyFixed (directValid valid) (fromEnv ctx) equalLaw
  have s := equalsOk l.left r.left
  have t := equalsOk l.right r.right
  have z := arrowOk s t
  have mid := arrowOk (equalsOk r.left r.right) z
  exact ⟨s,t,⟨_,applyRow ctx z (applyRow ctx mid a.check l.proof.check) r.proof.check⟩⟩

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path