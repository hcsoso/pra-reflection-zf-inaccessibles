import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainPredecessor
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialLaw
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeftFire
import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedRead
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 450000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Numerics
namespace Eval
variable {S : Slot 2} {p q : Program 3} {x y z a g b u v : Term n}
variable {Γ : List (Formula 2)} {W G X Y Z A B C U V : Term 2}
set_option pp.maxSteps 120

open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (Ready)
open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (applyZero)
open SourceProgram.Checked (run runOk)
open RootCut (four)
open Safe (probe probeOk)
open Links (added denied cutRead)
open Carry (read wide number)

open Dynamic.Session.PhysicalLaunch.NumberSite
open TreeScan.Travel.Agreement
open TreeScan.Travel.Inputs
open Transfer
open Script.Scan (tl hd)
open TreeScan.Travel (mem memTail memHead)
open Links (minus has)
open Fabric.Agree.Rule (applyAt)
open DynamicSite (Bound wide safe)
open DynamicSite.Callback (production localSlot localGood boundAt)
variable {s t : DynamicSite} {i j k : Nat} {d : Term n}
variable {D N I F : Term 2}



variable {w c e f τ l : Term n}

open PathFold.Packed
open Quote (Link)
variable {T : Slot n}

open ClaimCode.Path (raised raiseApp raiseRef vectorCons vectorNil appMove)
open NumberSaved.Action (bin uni raiseBin)
open SeedDenotation (tag arithmetic pair)
open SourceProgram.Checked.AllowanceRead (target)
open Fabric.Agree
open Translation (split)
variable {o j₀ k₀ : Term n}
attribute [local irreducible] Arithmetic.Certificate.program

open Template (pairMove)
open SourceProgram.Checked (AllowanceRead.call)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {m₀ : Nat} {t r₀ : Term 1} {ρ : Fin 1 → Term n}

variable {M : Nat}
open NumberSaved.Action (diag)
open SeedDenotation (boundVar localEq freeEq)

open TreeScan.Travel (fst snd)
open NumberSaved.Action (emit readBack total)
open ChainCode (translate)
variable {μ : Term n}

open Fabric (Triple firstOut secondOut second)
open DynamicSite (model)
variable {p₀ q₀ a₀ b₀ c₀ f₀ y₀ z₀ : Term n}

open Paired.Tape (selectZero selectSucc)
open Paired (variableAt port constant nearSite hitSite farSite savedProgram)

open SeedDescent.DepthFold (Check Contract Blueprint runSub)
open Paired.Tape (subApp)
open PathFold.Packed (Vector.Equal)
variable {r₁ r₂ : Term n} {v₀ v₁ : Fin 9 → Term n}

open SeedDescent.DepthFold.Contract (clause)

open Paired.Tape (renameVar renameBlank renameNext renameBoth)

namespace Stable
open TupleCode (first rest stack)
open Chains (state before depth prepared advanceBody advanceSource advanceArg pass)
open Sequence (headEq restEq)
variable {o r : Bool} {ι : Term n}


open Bounds (inTerm)
open SeedDenotation (tag)
open ClaimCode.Path (raised)
variable {op : Program 2} {J : Formula 6}

def condition (z : Term n) := Formula.eq (fst z) .zero
def fix (u a : Term n) := Formula.eq (raised u a) a
def action (op : Program 2) (z d a : Term n) (Δ : List (Formula n)) :=
  Proof Δ (fix (snd z) (.binary op a d))
def check (op : Program 2) : Check where
  formula := .imp (condition (.var 0))
    (fix (snd (.var 0)) (.binary op (.var 2) (.var 1)))
  plain := .imp (.eq _ _) (.eq _ _)

theorem checkEq (op : Program 2) (z d a p : Term n) :
    (check op).accepts z d a p = Formula.imp (condition z) (fix (snd z) (.binary op a d)) := by
  simp only [Check.accepts,check,Formula.subst,condition,fix,ClaimCode.Path.raised,fst,snd,
    Term.subst_binary,Term.subst_unary,Term.subst_zero]
  rfl

def pass (h : Proof Δ ((check op).accepts z d a p₀)) (r : Proof Δ (condition z)) : action op z d a Δ := by
  rw [checkEq] at h
  exact h.impElim r

def tagged (j : Nat) (h : Proof Δ (fix u x)) : Proof Δ (fix u (SeedDenotation.tag j x)) :=
  (raiseTag _ _ _).eqTrans (binMove .nodeCode (.refl _) h)

def paired (h : Proof Δ (fix u x)) (k : Proof Δ (fix u y)) : Proof Δ (fix u (SeedDenotation.pair x y)) :=
  (raisePair _ _ _).eqTrans (binMove .pairCode h k)

def template (J : Formula 6) (a : Term 6) :=
  action DenialCode.termP (.var 0) (.var 1) a [condition (.var 0),J]

def certify {a : Term 6} (r : template J a) : Proof [] (clause J (check DenialCode.termP) a .zero) := by
  unfold clause
  rw [checkEq]
  exact .impIntro (.impIntro r)

def env {J : Formula 6} :
    Proof [condition (.var (n := 6) 0),J] (condition (.var 0)) := .logical (.premise .zero)
def side {J : Formula 6} : Proof [condition (.var 0),J] J :=
  PRA.under _ (.logical (.premise .zero))

def room := SeedDescent.room (.var (n := 6) 0) (.var 1)
def varRead (h : Proof Δ (condition z)) (p : Proof Δ (Internal.lower (SeedDescent.room z d) (.unary .succ a))) :
    action DenialCode.termP z d (cons .zero a) Δ := by
  have b := replaceBound ((mapTwo .add h (.refl d)).eqTrans (zeroAdd d)) (.refl _) p
  exact stable _ (SeedDenotation.localEq _ _ (posDiff b)) (bound _ _)

def varRule : template (Internal.lower room (.unary .succ (.var 2))) (cons .zero (.var 2)) :=
  varRead env side

def zeroRead (u d : Term n) (e : Proof Δ (.eq a .zero)) :
    Proof Δ (fix u (SeedDenotation.arithmetic (cons .one a) d)) :=
  stable _ ((mapTwo DenialCode.termP (mapTwo .nodeCode (.refl .one) e) (.refl _)).eqTrans (SeedDenotation.zeroEq d))
    (tagged 1 (lit _))

def literalRule : template (.eq (.var 2) .zero) (cons .one (.var 2)) :=
  zeroRead _ _ side


def nextRule :
    template (.conj (inTerm room (.var 2)) ((check DenialCode.termP).accepts (.var 0) (.var 1) (.var 2) (.var 4)))
      (cons (.numeral 2) (.var 2)) := by
  let j := Formula.conj (inTerm room (.var 2)) ((check DenialCode.termP).accepts (.var 0) (.var 1) (.var 2) (.var 4))
  have a := side (J := j)
  exact stable _ (SeedDenotation.succEq _ _) (tagged 2 (pass a.conjRight env))

def binaryGuard := Formula.conj (inTerm room (.var 2)) (.conj (inTerm room (.var 3))
    (.conj ((check DenialCode.termP).accepts (.var 0) (.var 1) (.var 2) (.var 4))
      ((check DenialCode.termP).accepts (.var 0) (.var 1) (.var 3) (.var 5))))

def binRule (mul : Bool) :
    template binaryGuard (split (.numeral (Library.Partial.key mul)) (.var 2) (.var 3)) := by
  have a := (side (J := binaryGuard)).conjRight.conjRight
  let r := paired (pass a.conjLeft env) (pass a.conjRight env)
  cases mul
  · exact stable _ (SeedDenotation.addEq _ _ _) (tagged 3 r)
  · exact stable _ (SeedDenotation.mulEq _ _ _) (tagged 4 r)

def plan : Blueprint :=
  ⟨.zero,.zero,.zero,.zero,.zero,.zero,.zero,.zero,.zero,.zero,.zero⟩

def contract : Contract := ⟨check DenialCode.termP,Terms.unit,Terms.unit⟩

def casesProof : contract.Cases plan :=
  ⟨certify varRule,certify literalRule,certify nextRule,certify (binRule false),
    certify (binRule true),.impIntro (.refl _),.impIntro (.refl _),.impIntro (.refl _),
    .impIntro (.refl _),.impIntro (.refl _),.impIntro (.refl _)⟩

def termRead (h : Proof Δ (condition z)) (ok : Proof Δ (inTerm (SeedDescent.room z d) a)) :
    action DenialCode.termP z d a Δ := by
  have c := casesProof.laws.termProof z d ok
  have valid : Proof Δ ((check DenialCode.termP).accepts z d a (plan.rules.term z d a)) :=
    (check DenialCode.termP).decode c
  exact pass valid h


end Stable
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
