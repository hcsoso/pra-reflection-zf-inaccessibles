import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineEmbedLink
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainRead
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan
open Slot (compiled peak)
open ScannerCode (fixedP)
variable {n : Nat} {Δ : List (Formula n)} {S : Slot n}
variable {x y z : Term n} {p q r : Program 3}
set_option maxHeartbeats 150000
set_option maxRecDepth 6000
set_option pp.maxSteps 180

open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open FixedLookup.NumberGate (truthAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.Prune (peel)
open FixedBook (full)
open Slot (registerNode registerContext)


open Dynamic.Session.PhysicalLaunch
open ProofPort (Stack statement stack)
open NumberSite.DynamicSite.Callback.MountedMenu (useBatch)
open MinimumFold.Pack (Expressible Frame)
open MinimumFold.Pack.ContextCode (Batch)
open Pattern (Slots)
open Uniform (hypotheses)
open Uniform.Fields.SeedScanner (Engines)
variable {F : Term 2 → Slot 2} {G : Term 2 → Term 2} {w : Term 2} {σ : Slots 2 31}
variable {L : HistoryInduction.Language} {d : Nat}



namespace ForEngine.Outer.Main
open Script.Scan
open Dynamic.Session
open TreeScan.Library
variable {t : Slot 2}

open Lowering
open Uniform.Fields.SeedScanner
open Template (Row HistoryRow)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
variable {g f l a b c : Term n}

open Template (pairMove)
open Safe (apply3)
open TreeScan.Travel.Inputs
open SourceProgram.Checked.AllowanceRead (target)
variable {Γ : List (Formula 2)} {A B C D E W U V : Term 2}


open AnswerCode.Route.Service (numeralStep)
open Quote (Link)
variable {g₀ : Term 2}

def alive (ctx : Proof Γ (envOk W g₀)) (h : Proof Γ (nonzeroTerm A)) :
    Row Γ W g₀ (Assembly.neg (equals (target A) (Pattern.expr (fun _ : Fin 1 => A) .zero))) := by
  have eq := (mapOne Target.numerals ((zeroCases A).impElim h)).eqTrans (numeralStep _)
  have v := numeralOk (Δ := Γ) W (.unary .pred A)
  have r : Row Γ W g₀ (apart (target (.unary .pred A))) := ⟨_,apartRow ctx v⟩
  have z := (Quote.quoteZero (Δ := Γ) (xs := fun _ : Fin 1 => A)).symmEq.eqTrans
    ClaimCode.Matching.numeralBase
  exact r.cast (pairMove 3 (pairMove 1 eq z) (.refl _)).symmEq

def up (ctx : Proof Γ (envOk W g₀)) (p : Program 1) (l : Link Γ W g₀ A (target B)) :
    Link Γ W g₀ (Quote.call p (fun _ => A)) (target (.unary p B)) := by
  let x : Fin 1 → Term 2 := Fin.cases B Fin.elim0
  exact Quote.chain ctx (Quote.replaceAll ctx p (xs := fun _ => A) (ys := Quote.nums x)
    (fun i => Fin.cases l (fun j => Fin.elim0 j) i)) (Quote.compile p ctx x)

def rootContext (ctx : Proof Γ (envOk W g₀)) (h : Proof Γ (.eq (TreeScan.ctx A) (TreeScan.push B .zero))) :
    let σ := Safe.args3 U (target B) (target A)
    Row Γ W g₀ (Pattern.form (direct σ)
      (.eq (TreeScan.ctx (.var 2)) (TreeScan.push (.var 1) .zero))) := by
  have v := Quote.same ctx (numeralOk _ A)
  have l := up ctx .rightCode (up ctx .rightCode (up ctx .leftCode (up ctx .pred v)))
  have r := Quote.compile .nodeCode ctx (Scan.slots B .zero)
  have right := Quote.Embed.sym ctx r
  let k := Quote.chain ctx (Quote.cast l (.refl _) (mapOne Target.numerals h)) right
  have z := Quote.quoteZero (Δ := Γ) (xs := Safe.args3 U (target B) (target A))
  exact (Quote.cast k (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode z (.refl _))))))).row

end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
