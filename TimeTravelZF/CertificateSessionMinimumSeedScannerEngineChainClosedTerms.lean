import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainConcrete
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
namespace Closed
open Bounds (inTerm)
variable {J : Formula 6}

def Wd (z : Term n) := fst (snd z)
def Gm (z : Term n) := snd (snd z)
def context (z : Term n) := Formula.conj (.eq (fst z) .zero) (envOk (Wd z) (Gm z))
def action (op : Program 2) (z d a : Term n) (Δ : List (Formula n)) :=
  Link Δ (Wd z) (Gm z) (.binary op a d) (target a)

def check (op : Program 2) : Check where
  formula := .imp (context (.var 0))
    (Report.link (Wd (.var 0)) (Gm (.var 0)) (.binary op (.var 2) (.var 1)) (target (.var 2)) (.var 3))
  plain := .imp (.conj (.eq _ _) (.eq _ _)) (Report.linkPlain ..)

theorem checkEq (op : Program 2) (z d a p : Term n) :
    (check op).accepts z d a p = Formula.imp (context z)
      (Report.link (Wd z) (Gm z) (.binary op a d) (target a) p) := by
  simp only [Check.accepts,check,Formula.subst,Report.subLink,context,Wd,Gm,envOk,fst,snd,
    SourceProgram.Checked.AllowanceRead.target,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]
  rfl

variable {op : Program 2}
def pass (h : Proof Δ ((check op).accepts z d a p₀)) (r : Proof Δ (context z)) : action op z d a Δ := by
  rw [checkEq] at h
  exact Report.get (h.impElim r)

def payload (w g : Term n) := Travel.pair .zero (Travel.pair w g)
def widthEq (w g : Term n) : Proof Δ (.eq (Wd (payload w g)) w) :=
  (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
def gammaEq (w g : Term n) : Proof Δ (.eq (Gm (payload w g)) g) :=
  (mapOne .rightCode (pairFields.right _ _)).eqTrans (pairFields.right _ _)
def start (ctx : Proof Δ (envOk w g)) : Proof Δ (context (payload w g)) :=
  .conjIntro (pairFields.left _ _) ((mapTwo Context.valid (gammaEq _ _) (widthEq _ _)).eqTrans ctx)
def roomEq (h : Proof Δ (context z)) (d : Term n) :
    Proof Δ (.eq (SeedDescent.room z d) d) :=
  (mapTwo .add h.conjLeft (.refl d)).eqTrans (zeroAdd _)

def finish (r : action op (payload w g) d a Δ) : Link Δ w g (.binary op a d) (target a) :=
  ⟨(mapTwo Expression.valid (.refl _) (widthEq w g).symmEq).eqTrans r.left,
    (mapTwo Expression.valid (.refl _) (widthEq w g).symmEq).eqTrans r.right,
    r.row.code,r.row.check.eqTrans (mapTwo .nodeCode (widthEq _ _) (mapTwo .nodeCode (gammaEq _ _) (.refl _)))⟩

def template (J : Formula 6) (a : Term 6) :=
  action DenialCode.termP (.var 0) (.var 1) a [context (.var 0),J]

def certify {a : Term 6} (r : template J a) : Proof [] (clause J (check DenialCode.termP) a r.row.code) := by
  unfold clause
  rw [checkEq]
  exact .impIntro (.impIntro (Report.put r))

def env {J : Formula 6} :
    Proof [context (.var (n := 6) 0),J] (context (.var 0)) := .logical (.premise .zero)
def side {J : Formula 6} : Proof [context (.var 0),J] J :=
  PRA.under _ (.logical (.premise .zero))

def room := SeedDescent.room (.var (n := 6) 0) (.var 1)

def varRead (h : Proof Δ (context z)) (p : Proof Δ (Internal.lower (SeedDescent.room z d) (.unary .succ a))) :
    action DenialCode.termP z d (cons .zero a) Δ := by
  have b := replaceBound (roomEq h d) (.refl _) p
  let r := (Quote.Embed.tagAt h.conjRight 0 (Quote.Embed.literalAt h.conjRight a)).link
  exact Quote.cast r (SeedDenotation.localEq _ _ (posDiff b)).symmEq (.refl _)

def varRule : template (Internal.lower room (.unary .succ (.var 2))) (cons .zero (.var 2)) :=
  varRead env side

def zeroRead (ctx : Proof Δ (envOk w g)) (d : Term n) (e : Proof Δ (.eq a .zero)) :
    Link Δ w g (SeedDenotation.arithmetic (cons .one a) d) (target (cons .one a)) := by
  have z : Proof Δ (.eq (target .zero) (.numeral (Target.N 0))) := Ground.unary (Δ := Δ) Target.numerals 0
  rw [Target.startNat] at z
  let r := Quote.tag ctx 1 (Quote.cast (Quote.same ctx (literalOk _)) (.refl _) z.symmEq)
  have c := mapTwo .nodeCode (.refl .one) e.symmEq
  exact Quote.cast r ((SeedDenotation.zeroEq d).symmEq.eqTrans (mapTwo DenialCode.termP c (.refl _)))
    (mapOne Target.numerals c)

def literalRule : template (.eq (.var 2) .zero) (cons .one (.var 2)) :=
  zeroRead env.conjRight _ side

def nextRule :
    template (.conj (inTerm room (.var 2)) ((check DenialCode.termP).accepts (.var 0) (.var 1) (.var 2) (.var 4)))
      (cons (.numeral 2) (.var 2)) := by
  let j := Formula.conj (inTerm room (.var 2)) ((check DenialCode.termP).accepts (.var 0) (.var 1) (.var 2) (.var 4))
  have a := side (J := j)
  exact Quote.cast (Quote.tag env.conjRight 2 (pass a.conjRight env)) (SeedDenotation.succEq _ _).symmEq (.refl _)

def binaryGuard := Formula.conj (inTerm room (.var 2)) (.conj (inTerm room (.var 3))
    (.conj ((check DenialCode.termP).accepts (.var 0) (.var 1) (.var 2) (.var 4))
      ((check DenialCode.termP).accepts (.var 0) (.var 1) (.var 3) (.var 5))))

def binRule (mul : Bool) :
    template binaryGuard (split (.numeral (Library.Partial.key mul)) (.var 2) (.var 3)) := by
  have a := (side (J := binaryGuard)).conjRight.conjRight
  let r := Quote.join env.conjRight (pass a.conjLeft env) (pass a.conjRight env)
  cases mul
  · exact Quote.cast (Quote.tag env.conjRight 3 r) (SeedDenotation.addEq _ _ _).symmEq (.refl _)
  · exact Quote.cast (Quote.tag env.conjRight 4 r) (SeedDenotation.mulEq _ _ _).symmEq (.refl _)

def plan : Blueprint :=
  ⟨varRule.row.code,literalRule.row.code,nextRule.row.code,
    (binRule false).row.code,(binRule true).row.code,.zero,.zero,.zero,.zero,.zero,.zero⟩

def contract : Contract := ⟨check DenialCode.termP,Terms.unit,Terms.unit⟩

def casesProof : contract.Cases plan :=
  ⟨certify varRule,certify literalRule,certify nextRule,certify (binRule false),
    certify (binRule true),.impIntro (.refl _),.impIntro (.refl _),.impIntro (.refl _),
    .impIntro (.refl _),.impIntro (.refl _),.impIntro (.refl _)⟩

def termRead (h : Proof Δ (context z)) (ok : Proof Δ (inTerm (SeedDescent.room z d) a)) :
    action DenialCode.termP z d a Δ := by
  have c := casesProof.laws.termProof z d ok
  have valid : Proof Δ ((check DenialCode.termP).accepts z d a (plan.rules.term z d a)) :=
    (check DenialCode.termP).decode c
  exact pass valid h

end Closed
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
