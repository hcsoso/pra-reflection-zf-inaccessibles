import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainClosedBook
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

namespace Contexts
open TupleCode (first rest stack)
open Chains (state before depth prepared advanceBody advanceSource advanceArg pass)
open Sequence (headEq restEq)
variable {o r : Bool} {ι : Term n}


def test (r : Bool) := if r then Program.contextMember else Lists.member
def query (r : Bool) (x c : Term n) := Term.binary (test r) c (tagTerm 8 x)
def seen (r : Bool) (a c : Term n) :=
  Pattern.form (direct (Scan.slots a c)) (.eq (query r (.var 0) (.var 1)) .one)

theorem seenEq (r : Bool) (v : Fin m → Term n) (a c : Term m) :
    seen r (Pattern.expr v a) (Pattern.expr v c) =
    Pattern.form (direct v) (.eq (query r a c) .one) := by
  let z := Scan.slots (Pattern.expr v a) (Pattern.expr v c)
  change equals (Pattern.expr z (query r (.var 0) (.var 1))) (Pattern.expr z .one) = _
  unfold z
  rw [Carry.exprPair,Carry.exprPair,Term.subst_one]
  simp only [query,tagTerm,Term.subst_binary,Pattern.substNum]
  rfl

def move (r : Bool) (e : Proof Δ (.eq a b)) (f : Proof Δ (.eq c d)) :
    Proof Δ (.eq (seen r a c) (seen r b d)) :=
  Carry.formMove (v := Scan.slots a c) (z := Scan.slots b d)
    (fun i => Fin.cases e (Fin.cases f (fun u => Fin.elim0 u)) i) _

def head (r : Bool) (env : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (hc : Proof Δ (expression w c)) : Row Δ w g (seen r a (Links.denied a c)) := by
  let v := Scan.slots a c
  have ok : ∀ j, Proof Δ (expression w (v j)) := Fin.cases ha (Fin.cases hc (fun i => Fin.elim0 i))
  have e : seen r a (Links.denied a c) =
      Pattern.form (direct v) (.eq (query r (.var 0) (deniedCtx (.var 0) (.var 1))) .one) := by
    change seen r (Pattern.expr v (.var 0)) (Links.denied (Pattern.expr v (.var 0))
      (Pattern.expr v (.var 1))) = _
    rw [Links.deniedEq,seenEq]
  rw [e]
  apply Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env)
  cases r
  · exact memHead _ _
  · exact presentHead _ _

def recast (env : Proof Δ (envOk w g)) (hc : Proof Δ (expression w c))
    (h : Link Δ w g a b) (p : Row Δ w g (seen r a c)) :
    Row Δ w g (seen r b c) := by
  let v := Scan.slots a c
  let u := Scan.slots b c
  have ok : ∀ j, Proof Δ (expression w (v j)) := Fin.cases h.left (Fin.cases hc (fun i => Fin.elim0 i))
  let f := query r (.var (n := 2) 0) (.var 1)
  let l := Quote.Embed.Arg.rewriteTerm env u v
    (Fin.cases (Quote.Embed.sym env h) (Fin.cases (Quote.same env hc) (fun j => Fin.elim0 j))) f
  let q : Link Δ w g (Pattern.expr v f) (Pattern.expr v .one) :=
    ⟨l.right,Pattern.exprProof _ ok _,p⟩
  exact (Quote.chain env l q).row

def prev (o : Bool) (ι b : Term n) :=
  if o then translate .zero (.ternary RenameCode.rename (Arity.wrap 10 ι b) .zero ι) .zero
  else translate ι (Arity.wrap 11 ι b) .zero

def prevMove (o : Bool) (e : Proof Δ (.eq ι l)) (f : Proof Δ (.eq a b)) :
    Proof Δ (.eq (prev o ι a) (prev o l b)) := by
  cases o
  · exact mapTwo Substitution.raise e (mapTwo InstanceCode.formulaP (mapTwo _ e f) (.refl _))
  · exact mapTwo Substitution.raise (.refl _) (mapTwo InstanceCode.formulaP
      (mapThree RenameCode.rename (mapTwo _ e f) (.refl _) e) (.refl _))

def current (o : Bool) (d b c ι : Term n) := TupleCode.ctx (state o d b c ι)
def position (o r : Bool) (d b c ι : Term n) :=
  seen r (prev o (.binary .sub (depth o d) ι) b) (current o d b c ι)

def advanceCtx (o : Bool) (d b c ι : Term n) :
    let x := state o d b c ι
    Proof Δ (.eq (current o d b c (.unary .succ ι)) (Links.denied (Chains.payload o x) (TupleCode.ctx x))) :=
  headEq (restEq (restEq (Chains.desc _ _ _ _ _)))

def nextPosition (r : Bool) (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Chains.prepared d b c)) (lt : Proof Δ (Internal.lower (depth o d) (.unary .succ ι))) :
    Row Δ (.unary .succ d) g (position o r d b c (.unary .succ ι)) := by
  let h := ((Chains.pass o d b c ι).impElim ready).impElim (withinPrev lt)
  let y := head r env (advanceBody ready h lt) h.conjRight.conjRight
  let e := prevMove o ((mapOne .pred h.conjLeft).eqTrans (Internal.subSucc _ _).symmEq) h.conjRight.conjLeft
  have v : Proof Δ (.eq (Chains.payload o (state o d b c ι)) (prev o (.binary .sub (depth o d) (.unary .succ ι)) b)) := by
    cases o <;> exact e
  exact y.cast (move r v (advanceCtx _ _ _ _ _).symmEq)

def moveCurrent (e : Proof Δ (.eq ι l)) :
    Proof Δ (.eq (current o d b c ι) (current o d b c l)) :=
  mapOne tailP (mapOne headP (mapOne headP (mapTwo (TupleCode.run (Chains.down o)) e (.refl _))))

def movePosition (e : Proof Δ (.eq ι l)) :
    Proof Δ (.eq (position o r d b c ι) (position o r d b c l)) :=
  move r (prevMove o (mapTwo .sub (.refl _) e) (.refl b)) (moveCurrent e)

def positionAt (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Chains.prepared d b c))
    (base : Row Δ (.unary .succ d) g (position o r d b c .zero))
    (lt : Proof Δ (Internal.lower (depth o d) ι)) : Row Δ (.unary .succ d) g (position o r d b c ι) := by
  let H := Formula.eq ι (.unary .succ (.unary .pred ι))
  have pos : Proof (H :: Δ) H := .logical (.premise .zero)
  let q := nextPosition r (PRA.under H env) (PRA.under H ready)
    (TreeScan.replaceBound (.refl _) pos (PRA.under H lt))
  let b₀ : Row (.eq ι .zero :: Δ) (.unary .succ d) g (position o r d b c .zero) :=
    ⟨_,PRA.under _ base.check⟩
  let a := b₀.cast (movePosition (l := ι) (Proof.symmEq (.logical (.premise .zero))))
  let z := q.cast (movePosition pos.symmEq)
  refine ⟨.ternary .ifZero ι a.code z.code, casesOf (zeroCases ι) ?_ ?_⟩
  · exact (mapOne (course Base.proofStep)
      (selectZero (a := ι) (.logical (.premise .zero)) _ _)).eqTrans a.check
  · exact (mapOne (course Base.proofStep)
      (selectSucc pos _ _)).eqTrans z.check

end Contexts
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
