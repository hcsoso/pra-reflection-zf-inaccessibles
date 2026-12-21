import TimeTravelZF.CertificateArchiveAddress
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan
open TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
open Inaccessible.Induction
open NumericBridge.Tower (Site)
variable {n : Nat} {Δ : List (Formula n)} {G : Site n} {u f x c z a b t : Term n}
set_option maxHeartbeats 1800000

/-- The right argument is any target term. No decoding into a Lean formula
is needed to apply either constructor inversion. -/
def record (G : Site n) (u f x c z t : Term n) :=
  Formula.conj
    (.conj (Nested.archived G.level G.budget G.table G.pages G.board G.log G.bound u f x c)
      (Deep.ok c))
    (.conj (agreement u z f t) (compatible f t))

def align (h : Proof Δ (record G u f x c z t)) (e : Proof Δ (.eq t a)) :
    Proof Δ (record G u f x c z a) :=
  .conjIntro h.conjLeft (.conjIntro
    (h.conjRight.conjLeft.eqTrans (mapTwo (Partial.Walk.run true) e (.refl _)))
    (Links.join h.conjRight.conjRight (Links.formulaEq e)))

def invertPair (h : Proof Δ (record G u f x c z (joinCode 9 a b))) :
    Proof Δ (.conj (record G u (lhs f) (lhs x) (lhs c) z a)
      (record G u (rhs f) (rhs x) (rhs c) z b)) := by
  have raw := h.conjRight.conjRight
  have eq := Cert.exposePair (Inspect.expose (j := 9) raw)
  have shape := Cert.ordered (Links.join (Links.formulaEq eq.symmEq) raw)
  have v := Parametric.relabel (.refl _) eq (.refl _) h.conjLeft.conjLeft
  have tree := Proof.conjRight (Parametric.split (d := Travel.pair (lhs f) (rhs f)) v)
  have proof := LeastDeep.split (f := Travel.pair (lhs f) (rhs f)) v h.conjLeft.conjRight
  have links := ProofTree.arithmeticPair (y := u) (v := z) (a := lhs f) (b := rhs f)
    (f := a) (g := b)
    ((mapTwo (Partial.Walk.run true) eq.symmEq (.refl _)).eqTrans h.conjRight.conjLeft)
  exact .conjIntro
    (.conjIntro (.conjIntro
      (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft tree))
      proof.conjLeft) (.conjIntro links.conjLeft shape.conjLeft))
    (.conjIntro (.conjIntro
      (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight tree))
      proof.conjRight) (.conjIntro links.conjRight shape.conjRight))

def invertExists (h : Proof Δ (record G u f x c z (tagTerm 11 a))) :
    Proof Δ (record G (Env.extended true u (lhs x)) (tl f) (rhs x) (lhs c)
      (Env.extended true z (lhs x)) a) := by
  have raw := h.conjRight.conjRight
  have eq := Cert.Transport.numberTag (Inspect.expose raw)
  have v := Parametric.relabel (.refl _) eq (.refl _) h.conjLeft.conjLeft
  exact .conjIntro
    (.conjIntro (.conjRight (Parametric.number v)) (LeastDeep.unpackNumber v h.conjLeft.conjRight))
    (.conjIntro
      (Fusion.Form.openBoth (lhs x)
        ((mapTwo (Partial.Walk.run true) eq.symmEq (.refl _)).eqTrans h.conjRight.conjLeft))
      (Signature.unbindNumber (Links.join (Links.formulaEq eq.symmEq) raw)))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive