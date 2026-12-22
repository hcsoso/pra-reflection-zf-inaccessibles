import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterHandlers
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

variable {E k u fit Ξ}
variable {P Q : Program 2}

def extend (ps : List (Program 2)) (P : Program 2) := ps.foldr join P

def carries (ps : List (Program 2)) (h : Proof Δ (holds P s l)) :
    Proof Δ (holds (extend ps P) s l) := by
  match ps with
  | [] => exact h
  | b :: bs => exact right b (carries bs h)

theorem fold (ps : List (Program 2)) (h : ∀ Q ∈ ps, Denies E k u fit Ξ L Q Z)
    (b : Denies E k u fit Ξ L P Z) : Denies E k u fit Ξ L (extend ps P) Z := by
  induction ps with
  | nil => exact b
  | cons a ps ih =>
    exact combine (h a (List.mem_cons_self ..)) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

def kinds : List Kind := [.clash,.keep,.cut,.unpack,.split,.witness,.inst]
def rulesWith (P : Program 2) := extend (kinds.map test) P
def admit (P : Program 2) (z : Term n) {j : Kind} (h : Proof Δ (Structural.condition j l)) :
    Proof Δ (holds (rulesWith P) z l) := by
  let a := introTest j z h
  cases j
  · exact left _ a
  · exact right _ (left _ a)
  · exact right _ (right _ (left _ a))
  · exact right _ (right _ (right _ (left _ a)))
  · exact right _ (right _ (right _ (right _ (left _ a))))
  · exact right _ (right _ (right _ (right _ (right _ (left _ a)))))
  · exact right _ (right _ (right _ (right _ (right _ (right _ (left _ a))))))

theorem checkedRules (cap : Structural.required ≤ d) (h : Denies E k u fit Ξ L P Z) :
    Denies E k u fit Ξ L (rulesWith P) Z := by
  refine fold _ ?_ h
  intro p hp
  obtain ⟨kind,_,rfl⟩ := List.mem_map.mp hp
  exact structural kind cap

end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
