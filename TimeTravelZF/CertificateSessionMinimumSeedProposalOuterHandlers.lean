import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterChoice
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


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Slot (registerNode)
open HistoryInduction
namespace ChoiceCode
attribute [local irreducible] Arithmetic.Certificate.program
variable {R S : Program 2} {s l j : Term n}


open Joint.Stock (Visit Rows input premises entry)
open TreeSyntax (treeAt)
open Structural (Kind)
variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d) (Ξ : List (Formula 31))
variable {σ : Slots 2 31} {W G Y Z : Term 2}
local notation "T₀" => ForEngine.frame E k d (TreeSyntax.guard u)

structure AtNode (σ : Slots 2 31) (W G Y : Term 2) (L : HistoryInduction.Language)
    (Γ : List (Formula 2)) where
  valid : Admissible hypotheses σ W
  src : Proof Γ (MinimumFold.Pack.ContextCode.source.subst (Input.small X))
  env : Proof Γ (envOk (W.subst (Input.small X)) G)
  mem : Proof Γ (Lookup.occurs (Route.paths (treeAt u)) (treeAt u) Y)
  stock : ∀ A ∈ premises fit Ξ, Nonempty (HistoryRow L Γ (W.subst (Input.small X)) G (entry T₀ σ X A))

variable {E k u fit Ξ}
def AtNode.under (h : AtNode E k u fit Ξ σ W G Y L Γ) (a : Formula 2) :
    AtNode E k u fit Ξ σ W G Y L (a :: Γ) where
  valid := h.valid
  src := PRA.under a h.src
  env := PRA.under a h.env
  mem := PRA.under a h.mem
  stock := by
    intro b hb
    obtain ⟨r⟩ := h.stock b hb
    exact ⟨⟨r.code,PRA.under a r.check⟩⟩

variable (E k u fit Ξ)
def Denies (L : HistoryInduction.Language) (P : Program 2) (z : Term 2) :=
  ∀ {σ W G Y Γ}, AtNode E k u fit Ξ σ W G Y L Γ → Proof Γ (holds P z Y) →
    Nonempty (HistoryRow L Γ (W.subst (Input.small X)) G
      (Assembly.neg (equals ((node E k (d := d) (TreeSyntax.guard u) σ).subst (Input.small X))
        (target Y))))

variable {E k u fit Ξ}
theorem combine (p : Denies E k u fit Ξ L R Z) (q : Denies E k u fit Ξ L S Z) :
    Denies E k u fit Ξ L (join R S) Z := by
  intro σ W G Y Γ h a
  let A := holds R Z Y
  obtain ⟨b⟩ := p (h.under A) (.logical (.premise .zero))
  obtain ⟨c⟩ := q (h.under A.neg) ((PRA.under A.neg (take a)).impElim (.logical (.premise .zero)))
  exact ⟨select b c⟩

theorem visit (h : Denies E k u fit Ξ L R Z) : Visit E k u fit Ξ R Z L := by
  intro τ w g v rows B y mem hit
  let C := Joint.Stock.input E k (TreeSyntax.guard u) fit τ w g Ξ
  have need : Proof B.ambient (C.plan.loop.needs X) := .logical (.premise (.succ .zero))
  rw [C.needs X] at need
  have st : ∀ A ∈ premises fit Ξ, Nonempty (HistoryRow L B.ambient (w.subst (Input.small X))
      (B.loop.env X) (entry (ForEngine.frame E k d (TreeSyntax.guard u)) τ X A)) := by
    intro A ha
    rw [← show B.loop.size X = w.subst (Input.small X) from C.sizeAt X]
    exact rows A ha
  have env : Proof B.ambient (envOk (w.subst (Input.small X)) (B.loop.env X)) := by
    unfold B
    rw [Input.stackAt]
    exact need.conjRight
  unfold B
  rw [Input.sizeAt,Layout.missAt,Input.plan,Input.atSmall]
  exact h (σ := τ) (W := w) ⟨v,need.conjLeft,env,mem,st⟩ hit

theorem structural (kind : Kind) (cap : Structural.required ≤ d) :
    Denies E k u fit Ξ L (test kind) Z := by
  intro τ w g y Γ h ok
  obtain ⟨launch⟩ := h.stock (Bridge.source (scannerAt fit) (.var 0))
    (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  obtain ⟨more⟩ := h.stock (remainingThree (scannerAt fit) (.var 0))
    (List.mem_append_left _ (List.Mem.head _))
  exact ⟨Structural.deny E k u fit kind X cap h.valid h.src h.env launch more (elimTest kind ok) h.mem⟩

end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
