import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineEmbedScan
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row pairMove)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Service (numeralStep)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 85
variable {n m r : Nat} {Δ : List (Formula n)} {w g x y z : Term n}
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Agreement hiding project
open Scan.MP
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}
open TreeScan.Travel.Inputs (Test.code Test.correct)
open BodyInduction (Closed holds)

namespace Embed
open TreeScan
open ZF.Bisimulation
open Inaccessible

open SourceProgram.Checked (run runMove runOk tagEq pairEq taggedAt pairedAt ok tagOk pairOk)
open SourceProgram (literal)
open Translation (leftAt rightAt)

def sym (ctx : Proof Δ (envOk w g)) (h : Link Δ w g x y) : Link Δ w g y x := by
  let v := slots x y
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases h.left (Fin.cases h.right (fun j => Fin.elim0 j))
  have law : Proof (n := 2) [] (.imp (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 0))) :=
    .impIntro (Proof.symmEq (.logical (.premise .zero)))
  let p := Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv ctx) law
  exact ⟨h.right,h.left,_,applyRow ctx (equalsOk h.right h.left) p.check h.row.check⟩

def render (x : Term n) := call (Source.render templates) (fun _ : Fin 1 => x)

def renderLink (ctx : Proof Δ (envOk w g)) (h : Link Δ w g a (target x)) :
    Link Δ w g (render a) (target (embedded (Pure.image x))) := by
  let v : Fin 1 → Term n := Fin.cases x Fin.elim0
  let b := chain ctx (replaceAll ctx (Source.render templates)
    (xs := fun _ => a) (ys := nums v) (fun i => Fin.cases h (fun j => Fin.elim0 j) i)) (compile (Source.render templates) ctx v)
  have e : Proof Δ (.eq (.app (Source.render templates) v) (embedded (Pure.image x))) :=
    unaryComp TriggerKeys.embedCode _ v (.refl _)
  exact cast b (.refl _) (mapOne Target.numerals e)

def symbolic (x : Term n) :
    Proof Δ (.eq (.unary EmbeddedCode.symbol x) (shape x)) :=
  binaryComp EmbeddedCode.shape (.proj 0) (.zero 1) (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _))

def interpreted (x : Term n) :
    Proof Δ (.eq (.unary EmbeddedCode.interpreted x) (shape (Pure.image x))) :=
  (unaryComp EmbeddedCode.symbol _ (Fin.cases x Fin.elim0) (.refl _)).eqTrans (symbolic _)

def compare (ctx : Proof Δ (envOk w g)) (h : Link Δ w g a (target x))
    (t : Proof Δ (holds test (pair w g) (Pure.image x))) :
    Link Δ w g (GroupCode.value (.unary EmbeddedCode.interpreted x)) (render a) :=
  chain ctx (cast (quoted ctx t) (runMove (interpreted x).symmEq) (.refl _))
    (sym ctx (renderLink ctx h))

def matrixLink (ctx : Proof Δ (envOk w g)) (h : Proof Δ (Uniform.admissible a b)) :
    Link Δ w g (GroupCode.value (.binary EmbeddedCode.matrix a b)) (render (Matrix.shape (Expose.body a b))) := by
  have m := Shape.quoted ctx (BodyInduction.body Shape.closed (pair w g) h)
  have l := compare ctx m (translated closed _ h)
  have e : Proof Δ (.eq (.binary EmbeddedCode.matrix a b) (.unary EmbeddedCode.interpreted (Expose.body a b))) :=
    unaryComp EmbeddedCode.interpreted _ (slots a b) (.refl _)
  exact cast l (runMove e.symmEq) (.refl _)

def atMember (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (hc : Proof Δ (expression w z)) (l : Link Δ w g b (render a))
    (h : Row Δ w g (Carry.member a z)) : Row Δ w g (Links.has b z) := by
  let v := RootCut.four a b z a
  have ok : ∀ i, Proof Δ (expression w (v i)) :=
    Fin.cases ha (Fin.cases l.left (Fin.cases hc (Fin.cases ha (fun j => Fin.elim0 j))))
  have law : Proof (n := 4) [] (.imp (.eq (.var 1) (rendered (.var 0)))
      (.imp (present (.var 2) (rendered (.var 0))) (present (.var 2) (.var 1)))) :=
    .impIntro (.impIntro (Transfer.Literal.member (Proof.symmEq (.logical (.premise (.succ .zero))))
      (.logical (.premise .zero))))
  let t := Links.liftTwo ctx ok law l.row
    ((congrArg (Row Δ w g) (Carry.memberEq v (.var 0) (.var 2))).mp h)
  exact (congrArg (Row Δ w g) (Links.hasEq v (.var 1) (.var 2))).mpr t

end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
