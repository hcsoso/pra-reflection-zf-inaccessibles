import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterLoopProof
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)

attribute [local irreducible] Arithmetic.Certificate.program
namespace Consistency
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open SourceProgram.Checked (tagEq pairEq taggedAt pairedAt)
open SourceProgram (literal)
open Inaccessible Inaccessible.Induction
open BodyInduction (Closed holds)
open Quote.Embed (shape embedded)
variable {x y z a b : Term n}

set_option maxHeartbeats 46000
open Source.Quote (lit)
def row (i : Term n) := cons (.numeral 5) (pair (cons .zero i) .zero)
def index (i : Term n) := pair (.unary .succ i) .zero
def repAt (i : Term n) := cons (.numeral 10) (cons (.numeral 9)
    (pair (row i) (.unary AuxCode.same (index i))))
def rawRep (i x : Term n) : Proof Δ (.eq (.binary AuxCode.rep i x) (repAt i)) := by
  let σ := slots i x
  have e : Proof Δ (.eq (.app (.proj 0) σ) i) := .equation (.proj 0 σ)
  have z : Proof Δ (.eq (.app (.zero 2) σ) .zero) := .equation (.zero σ)
  exact wrapAt 10 (wrapAt 9 (binaryComp .pairCode _ _ σ
    (wrapAt 5 (binaryComp .pairCode _ _ σ (wrapAt 0 e) z))
    (unaryComp AuxCode.same _ _ (binaryComp .pairCode _ _ σ (unaryComp .succ _ _ e) z))))

def rowEq (i x : Term n) :
    Proof Δ (.eq (form (row i)) (.binary (SourceProgram.tagged 5
      (SourceProgram.paired BookCode.variableP (Target.c (program (lit 0))))) i x)) := by
  let σ := slots i x
  have e : Proof Δ (.eq (.app (.proj 0) σ) i) := .equation (.proj 0 σ)
  have v := tagEq 0 (unaryComp literal _ _ e)
  have z : Proof Δ (.eq (.unary literal .zero) (.numeral (program (lit 0)))) :=
    iterBase (program (.zero 2)) Fuel.step
  exact (form5 (cons .zero i) .zero).eqTrans ((tag 5 (paired
    (SourceProgram.Checked.varEq i .zero) z)).eqTrans
    (tagEq 5 (pairEq v (constantAt (program (lit 0)) σ))).symmEq)

def rep (i x y : Term n) :
    Proof Δ (.eq (form (.binary AuxCode.rep i x)) (.binary BookCode.rep i y)) := by
  let σ := slots i y
  have e : Proof Δ (.eq (.app (.proj 0) σ) i) := .equation (.proj 0 σ)
  have r : Proof Δ (.eq (.binary BookCode.same i y) (.unary EmbeddedCode.sameP (index i))) :=
    unaryComp EmbeddedCode.sameP _ _ (binaryComp .pairCode _ _ σ (unaryComp .succ _ _ e)
      (.equation (.zero σ)))
  exact (shift (rawRep i x)).eqTrans ((form10 _).eqTrans ((tag 10 ((form9 _ _).eqTrans
    (tag 9 (paired (rowEq i y) (atom (.unary .succ i) .zero))))).eqTrans
      (tagEq 10 (tagEq 9 (pairEq (.refl (.binary (SourceProgram.tagged 5 (SourceProgram.paired BookCode.variableP (Target.c (program (lit 0))))) i y)) r))).symmEq))
end Consistency

namespace Consistency
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open SourceProgram.Checked (tagEq pairEq taggedAt pairedAt)
open SourceProgram (literal)
open Inaccessible Inaccessible.Induction
open BodyInduction (Closed holds)
open Quote.Embed (shape embedded)
variable {x y z a b : Term n}

set_option maxHeartbeats 55000
variable {f g h k : Program 2}
def join (l : Proof Δ (.eq (form (.binary f a x)) (.binary g a y)))
    (r : Proof Δ (.eq (form (.binary h a x)) (.binary k a y))) :
    Proof Δ (.eq (form (.binary (AuxCode.join f h) a x))
      (.binary (SourceProgram.tagged 9 (SourceProgram.paired g k)) a y)) := by
  have e := wrapAt 9 (binaryComp .pairCode f h (slots a x) (.refl _) (.refl _) (Δ := Δ))
  exact (shift e).eqTrans ((form9 _ _).eqTrans ((tag 9 (paired l r)).eqTrans
    (tagEq 9 (pairEq (.refl (.binary g a y)) (.refl (.binary k a y)))).symmEq))

def link : Respects (next AuxCode.link) (next BookCode.link) := by
  intro m Γ i a b x y e
  have k : Proof Γ (.eq (form (.binary (.proj 1) i x)) (.binary (.proj 1) i y)) :=
    (shift (.equation (.proj 1 (slots i x)))).eqTrans
      (e.eqTrans (Proof.equation (.proj 1 (slots i y))).symmEq)
  let σ := Scan.inputs i x a
  let ρ := Scan.inputs i y b
  exact (shift (binaryComp AuxCode.link _ _ σ (.equation (.proj 0 σ)) (.equation (.proj 1 σ)))).eqTrans
    ((join (rep i x y) k).eqTrans (binaryComp BookCode.link _ _ ρ
      (.equation (.proj 0 ρ)) (.equation (.proj 1 ρ))).symmEq)

def negative (h : Proof Δ (Uniform.admissible a b)) :
    Proof Δ (.eq (form (.binary (Target.wrapP 8 (AuxCode.signed.apply₂ (.proj 1) (.zero 2))) a b))
      (.binary (SourceProgram.tagged 8 (SourceProgram.generator.apply₁ (.proj 1))) a b)) := by
  let σ := slots a b
  have v : Proof Δ (.eq (.app (.proj 1) σ) b) := .equation (.proj 1 σ)
  exact (shift (wrapAt 8 (binaryComp AuxCode.signed _ _ σ v (.equation (.zero σ))))).eqTrans
    ((form8 _).eqTrans ((tag 8 (SignedLaw.signed h)).eqTrans
      (tagEq 8 (unaryComp SourceProgram.generator _ _ v)).symmEq))

def payload (h : Proof Δ (Uniform.admissible a b)) :
    Proof Δ (.eq (form (.binary AuxCode.payload a b)) (.binary BookCode.payload a b)) := by
  let σ := slots a b
  have v : Proof Δ (.eq (.app (.proj 0) σ) a) := .equation (.proj 0 σ)
  have l := (shift (unaryComp AuxCode.least _ _ v)).eqTrans
    ((least a).eqTrans (unaryComp EmbeddedCode.least _ _ v).symmEq)
  exact join l (join (matrix h) (negative h))

end Consistency

namespace Consistency
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open SourceProgram.Checked (tagEq pairEq taggedAt pairedAt)
open SourceProgram (literal)
open Inaccessible Inaccessible.Induction
open BodyInduction (Closed holds)
open Quote.Embed (shape embedded)
variable {x y z a b : Term n}

set_option maxHeartbeats 115000
def body (h : Proof Δ (Uniform.admissible a b)) :
    Proof Δ (.eq (form (.binary AuxCode.body a b)) (.binary BookCode.body a b)) := by
  let σ := slots a b
  have v : Proof Δ (.eq (.app (.proj 0) σ) a) := .equation (.proj 0 σ)
  exact (shift (binaryComp AuxCode.rows _ AuxCode.payload σ v (.refl _))).eqTrans
    ((loop link a (payload h)).eqTrans (binaryComp BookCode.rows _ BookCode.payload σ v (.refl _)).symmEq)
def base (h : Proof Δ (Uniform.admissible a b)) :
    Proof Δ (.eq (form (.binary AuxCode.base a b)) (.binary BookCode.base a b)) := by
  let σ := slots a b
  have e : Proof Δ (.eq (.app (succ.apply₁ (.proj 0)) σ) (.unary .succ a)) := unaryComp .succ _ _ (.equation (.proj 0 σ))
  exact (shift (binaryComp (AuxCode.wrap 10) _ AuxCode.body σ e (.refl _))).eqTrans
    ((loop (closeRule 10 form10) _ (body h)).eqTrans
      (binaryComp (BookCode.enclose 10) _ BookCode.body σ e (.refl _)).symmEq)
def badEq (h : Proof Δ (Uniform.admissible a b)) :
    Proof Δ (.eq (form (.binary (AuxCode.wrap 11) a (.binary AuxCode.base a b))) (.binary BookCode.bad a b)) :=
  (loop (closeRule 11 form11) a (base h)).eqTrans
    (binaryComp (BookCode.enclose 11) _ BookCode.base (slots a b) (.equation (.proj 0 _)) (.refl _)).symmEq
end Consistency
namespace ContextRead
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Script.Scan (nonzeroTerm liveEq)
open Transfer Aux Aux.Replay
open SourceProgram (tagged paired literal)
open Translation (lhsLt rhsLt fromLeft fromRight fromTail)
open Indexed (W fetch scan)
open Verify.Grammar (tagOk pairOk literalOk fixedLit fixedNum)
open Verify (gate)
variable {x y a b d : Term n} {p q s : Program 2}

open OpenCode (Part)
open TupleCode (rest stack run)
open Sequence (headEq restEq)
open CodeValidity (saved backEq)
open Evaluation (raw)
open AddressCode (pack packCtx packStep)
open Verify (gate)
set_option maxHeartbeats 90000

def move (e : Proof Δ (.eq x y)) : Proof Δ (.eq (raw x) (raw y)) :=
  mapTwo (Indexed.scan Quotation.step) e (.refl .zero)
def app (b : Bool) (x y : Term n) :
    Proof Δ (.eq (raw (AddressCode.app (gate b) x y)) (.binary (gate b) (raw x) (raw y))) :=
  (move (SourceProgram.Checked.codeEq (program (gate b)) (.equation (.proj 0 (slots x y)))
    (.equation (.proj 1 (slots x y))))).eqTrans (Verify.gateRaw b x y)

def cell (a g l r : Term n) :
    Proof Δ (.eq (TreeScan.ctx (raw (AddressCode.cell 1 a g l r))) (raw (pack g))) := by
  let s := Term.numeral (n := n) (program (Source.Quote.lit 1))
  have h := (app true s (AddressCode.pair a (pack g)) (Δ := Δ)).eqTrans
    (mapTwo .pairCode (.refl _) (app true a (pack g)))
  have e := (app false (AddressCode.pair s (AddressCode.pair a (pack g))) (AddressCode.pair l r)
    (Δ := Δ)).eqTrans (mapTwo .nodeCode h (app true l r))
  exact (ctxMap e).eqTrans (cellContext _ _ _ _ _)

def packOne (x : Term n) :
    Proof Δ (.eq (raw (pack (cons x .zero))) (cons (raw (AddressCode.quoted x)) .zero)) := by
  let c := constNat 1 (program (Source.Quote.lit 0))
  let σ := Scan.inputs x (.binary packCtx .zero .zero) .zero
  have z : Proof Δ (.eq (.binary packCtx .zero .zero) AddressCode.nil) :=
    (foldNil c packStep .zero).eqTrans (constantAt _ _)
  have e := (foldCons (Δ := Δ) c packStep x .zero .zero).eqTrans
    (binaryComp (AddressCode.combine .nodeCode) _ _ σ
      (unaryComp AddressCode.quote _ σ (.equation (.proj 0 σ)))
      ((Proof.equation (.proj 1 σ)).eqTrans z))
  exact (move e).eqTrans ((app false (AddressCode.quoted x) AddressCode.nil).eqTrans
    (mapTwo .nodeCode (.refl _) Verify.base))

open TupleCode (first)
variable (part : Part)
def input (d a g : Term n) := cons d (cons a (cons g .zero))
def returning (x d t : Term n) := TupleCode.first (CodeValidity.reverse part x d t d)
def returned (x i : Term n) (h : Proof Δ (TreeSyntax.ok t)) :
    Proof Δ (.eq (TreeScan.ctx (raw (returning part x (.unary .succ i) t)))
      (raw (pack (TupleCode.ctx x)))) := by
  let d := Term.unary .succ i
  have lt := withinSelf (Δ := Δ) d
  have k := ((TreeSyntax.runAt part x d t i).impElim h).impElim (withinPrev lt)
  have a := k.conjLeft.eqTrans ((mapOne headP (mapOne headP (mapOne headP
    (mapTwo (TupleCode.run part.down) ((posDiff lt).eqTrans (mapOne .succ (diffSelf d))) (.refl _))))).eqTrans
      (saved part x .zero))
  have e := Sequence.base (Δ := Δ) part.down x
  have g := (restEq (headEq a)).eqTrans (mapOne tailP (mapOne headP (mapOne headP e)))
  have step := (Sequence.next (Δ := Δ) Part.back i (cons t (stack (CodeValidity.state part x d)))).eqTrans
    (backEq _)
  exact (ctxMap (move (headEq step))).eqTrans ((cell _ _ _ _).eqTrans
    (move (mapTwo packCtx g (.refl _))))

def substitute (x t : Term n) (e : Proof Δ (.eq d i)) :
    Proof Δ (.eq (returning part x d t) (returning part x i t)) :=
  mapOne tailP (mapTwo (TupleCode.run Part.back) e
    (mapTwo .nodeCode (.refl t) (mapOne headP (mapOne headP (mapOne headP
      (mapTwo (TupleCode.run part.down) e (.refl x)))))))

def positive (i a g : Term n) (h : Proof Δ (TreeSyntax.ok t)) :
    Proof Δ (.eq (TreeScan.ctx (raw (returning part (input d a g) (.unary .succ i) t)))
      (raw (pack g))) := by
  have z : Proof Δ (.eq (input d a g) (cons d (cons a (cons g .zero)))) := .refl _
  exact (returned part _ _ h).eqTrans (move (mapTwo packCtx
    (headEq (restEq (restEq z))) (.refl _)))
end ContextRead
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer