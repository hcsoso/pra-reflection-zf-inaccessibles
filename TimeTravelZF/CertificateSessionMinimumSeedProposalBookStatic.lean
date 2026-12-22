import TimeTravelZF.CertificateSessionMinimumSeedProposalBookStaticQuote
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookStaticRoute
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent
open Program PRLogic PRA Scan Assembly Stopping
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open Inaccessible.Induction.Transfer
open Library (Site Reach)
open Library.Encode (val code)
variable {n : Nat} {Δ : List (Formula n)} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program
namespace Static

def Accept (P : Program 2) :=
  ∀ {n : Nat} {Δ : List (Formula n)} {x : Term n} (z : Term n),
    Proof Δ (.eq (.ternary (Index.lookup Index.entries) x .zero .zero) .one) →
    Proof Δ (ChoiceCode.holds P z x)

def reaches (h : Accept P) (z : Term n) (j : Index.Idx) :
    Proof Δ (Route.holds P z (code (Index.start j))) := by
  refine route (Index.start j).tree 0 0 (Index.start j).gamma ?_
  intro p s path
  exact h z (Index.intro Index.entries (j,p) .zero .zero
    ((Index.listed j p).mpr path.mem) (Index.exactAddress path).symmEq)

def good (h : Accept P) (z : Term n) (j : Index.Idx) :
    let B := Index.entry j
    Proof Δ (Opening.good P z (cons (.numeral (formulaCode B.bad)) .zero) (Evaluation.lower (addr B))) := by
  let B := Index.entry j
  let s := Index.start j
  have eq : Proof Δ (.eq (Evaluation.lower (addr B)) (code s)) :=
    (lowerAt B).eqTrans (Index.exactAddress (j := j) .here)
  have ctx : Proof Δ (.eq (TreeScan.ctx (code s)) (val (Source.Quote.contextP [B.bad]))) :=
    Stock.addressContext _ _ _ _
  exact .conjIntro (Script.Scan.liveEq eq.symmEq (Library.Encode.liveRaw _ _))
    (.conjIntro ((TreeScan.ctxMap eq).eqTrans (ctx.eqTrans (context B.bad).symmEq))
      ((mapTwo (Route.test P) (.refl _) eq).eqTrans (reaches h z j)))

def books (h : Accept P) : Books P :=
  fun z j => .conjIntro (syntaxAt _) (good h z j)

end Static
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent
