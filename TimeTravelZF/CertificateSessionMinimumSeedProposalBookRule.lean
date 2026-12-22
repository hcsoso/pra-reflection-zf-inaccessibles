import TimeTravelZF.CertificateSessionMinimumSeedProposalApplyResult
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationComplete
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

open FixedLookup.NumberGate (truthAt)
open Joint.Stock (RawLeaf)
open Joint.Stock.RawLeaf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric

variable {o : RawLeaf}

open Dynamic.Session.PhysicalLaunch
open MatrixDispatch (GraphOp)
open NumberSite.DynamicSite.Callback.MountedMenu.Raw (Indexed)
open MinimumFold.Pack.Physical.Setup.Restricted.WithStock (extras)
open MinimumFold.Pack.Physical.Setup.Restricted.Extended (extraWidth extraBound)

open Inaccessible.Induction
open Aux.Replay
variable {U : Term 2} {p₀ : Program 1}


open Inaccessible.Induction.Transfer
namespace LibraryCheck
open FixedLookup
open Slot (registerContext)
open Structural (reg vector)
open Template (pairMove)
variable {T : Slot 2}
def code := Index.lookup Index.entries

def law (q : Program 3) (v : Term n) :=
  Formula.imp (remainingThree q v) (.imp (truthAt v) (.imp (noSets v) (.imp (Bridge.source q v)
    (.imp (Slot.noSucc q v) (.imp (.imp (truthAt v) (numbers q v))
    (.imp (.imp (truthAt v) (leavesAt v)) (accept code (registerNode v)).neg))))))

def solve (room : Slot.VariableRoom 29 T) (l c b : Program 3) (v : Term n) :
    Procedure T [] (law (assembled l c b) v) := by
  let q := assembled l c b
  let A := [accept code (registerNode v),Formula.imp (truthAt v) (leavesAt v),
    Formula.imp (truthAt v) (numbers q v),Slot.noSucc q v,Bridge.source q v,noSets v,
    truthAt v,remainingThree q v]
  have yes : Procedure T A (accept code (registerNode v)) := .logical (.premise .zero)
  have leaves : Procedure T A (.imp (truthAt v) (leavesAt v)) :=
    .logical (.premise (.succ .zero))
  have num : Procedure T A (.imp (truthAt v) (numbers q v)) :=
    .logical (.premise (.succ (.succ .zero)))
  have no : Procedure T A (Slot.noSucc q v) :=
    .logical (.premise (.succ (.succ (.succ .zero))))
  have src : Procedure T A (Bridge.source q v) :=
    .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have sets : Procedure T A (noSets v) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  have truth : Procedure T A (truthAt v) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have more : Procedure T A (remainingThree q v) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  let r := inner l c
  have gt := room.lookup.book.room.scan.wide
  have ex := FixedLookup.down room.lookup r b src.conjLeft (Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.join gt no more)
  have missing := ((numbersAt finalSites finalSubset room.numbers v).impElim
    (pullNumbers room.lookup r b _ (num.impElim truth))).impElim (leaves.impElim truth)
  have gone := ((restoreAt fixedSites fixedSubset room.sets v).impElim sets).impElim missing
  have stop := ((instantiate Index.entries (fun _ h => h) room.lookup.casesOk v .zero .zero).impElim ex).impElim gone
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    (stop.impElim (Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.join gt src.conjRight.conjLeft yes)))))))))


theorem joinEq {a b c d : Term 2} (ab : a = b) (cd : c = d) :
    Assembly.conj a c = Assembly.conj b d := by rw [ab,cd]

theorem numbersForm (s : Slot 2) (τ : Slots 2 31) (p x : Term 2) (q : Program 3) (es : List Menu.Key) :
    s.form (Pattern.replace (Input.small p) τ) (noNumbers q (.var 0) es) =
    s.form (direct (Structural.vector (reg τ p) x)) (noNumbers q (.var 0) es) := by
  induction es with
  | nil => rfl
  | cons j es ih =>
    refine joinEq ?_ ih
    cases j <;> rfl

theorem absentForm (s : Slot 2) (τ : Slots 2 31) (p x : Term 2) (es : List Index.Key) :
    s.form (Pattern.replace (Input.small p) τ) (absent (.var 0) es) =
    s.form (direct (Structural.vector (reg τ p) x)) (absent (.var 0) es) := by
  induction es with
  | nil => rfl
  | cons j es ih =>
    exact joinEq rfl ih

def move (q : Program 3) (v y : Term n) : Proof [] (.imp (accept q (registerNode v)).neg
    (.imp (accept q y) (Formula.eq (registerNode v) y).neg)) := by
  let A := [Formula.eq (registerNode v) y,accept q y,(accept q (registerNode v)).neg]
  have h : Proof A (.eq (registerNode v) y) := .logical (.premise .zero)
  have a : Proof A (accept q y) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (.impIntro (.impElim (.logical (.premise (.succ (.succ .zero))))
    ((mapThree q h (.refl .zero) (.refl .zero)).eqTrans a))))


def roomFor (o : Program 3) := (Slot.formulaPeak (accept o (registerNode (.var (n := 4) 0))).neg).succ
abbrev width := roomFor code

def evaluate (o : Program 3) (env : Proof Γ (envOk W G)) (U X : Term 2)
    (h : Proof Γ (accept o X)) :
    Row Γ W G (Pattern.form (direct (Structural.vector U X)) (accept o (.var 1))) := by
  let τ := Structural.vector U X
  let r := Quote.compile o env (Safe.args3 X .zero .zero)
  have s := (mapOne Target.numerals h).eqTrans (Structural.numeral τ true)
  refine r.row.cast (pairMove 1 ?_ s)
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode Quote.quoteZero (mapTwo .nodeCode Quote.quoteZero (.refl _))))))


attribute [local irreducible] Index.entries fixedSites finalSites code
set_option maxHeartbeats 1350000

variable {τ : Slots 2 31} {y : Term 2}
def checks (q : Program 3) (J : List Menu.Key) (K : List Index.Key) (v : Term n) :=
  [remainingThree q v,truthAt v,noSets v,Bridge.source q v,Slot.noSucc q v,
    .imp (truthAt v) (noNumbers q v J),.imp (truthAt v) (absent v K)]

def ruleFor (q test : Program 3) (J : List Menu.Key) (K : List Index.Key) (v : Term n) :=
  Formula.imp (remainingThree q v) (.imp (truthAt v) (.imp (noSets v) (.imp (Bridge.source q v)
    (.imp (Slot.noSucc q v) (.imp (.imp (truthAt v) (noNumbers q v J))
    (.imp (.imp (truthAt v) (absent v K)) (accept test (registerNode v)).neg))))))

theorem applyRule (q test : Program 3) (J : List Menu.Key) (K : List Index.Key)
    (rule : Procedure T [] (ruleFor q test J K (.var (n := 4) 0)))
    (good : T.Good Γ)
    (val : Admissible Γ (direct (Structural.vector (reg τ X) y)) (w.subst (Input.small X)))
    (env : Proof Γ (envOk (w.subst (Input.small X)) g))
    (stock : ∀ A ∈ checks q J K (.var (n := 31) 0) ++ Ξ,
      Nonempty (HistoryRow L Γ (w.subst (Input.small X)) g
        (T.form (Pattern.replace (Input.small X) τ) A))) :
    Nonempty (HistoryRow L Γ (w.subst (Input.small X)) g
      (T.form (direct (Structural.vector (reg τ X) y)) (accept test (registerNode (.var 0))).neg)) := by
  let θ := Structural.vector (reg τ X) y
  let row := (rule.run good val (fromEnv env)).history L
  obtain ⟨h0⟩ := stock (remainingThree q (.var 0)) (.head _)
  obtain ⟨h1⟩ := stock (truthAt (.var 0)) (.tail _ (.head _))
  obtain ⟨h2⟩ := stock (noSets (.var 0)) (.tail _ (.tail _ (.head _)))
  obtain ⟨h3⟩ := stock (Bridge.source q (.var 0)) (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨h4⟩ := stock (Slot.noSucc q (.var 0)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  obtain ⟨h5⟩ := stock (Formula.imp (truthAt (.var 0)) (noNumbers q (.var 0) J)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  obtain ⟨h6⟩ := stock (Formula.imp (truthAt (.var 0)) (absent (.var 0) K)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have n5 : HistoryRow L Γ (w.subst (Input.small X)) g
      (T.form (direct θ) (.imp (truthAt (.var 0)) (noNumbers q (.var 0) J))) := by
    have eq := congrArg (arrow (T.form (direct θ) (truthAt (.var 0))))
      (numbersForm T τ X y q J)
    exact Eq.mp (congrArg (HistoryRow L Γ (w.subst (Input.small X)) g) eq) (show HistoryRow L Γ (w.subst (Input.small X)) g
      (arrow (T.form (direct θ) (truthAt (.var 0)))
        (T.form (Pattern.replace (Input.small X) τ) (noNumbers q (.var 0) J))) from h5)
  have n6 : HistoryRow L Γ (w.subst (Input.small X)) g
      (T.form (direct θ) (.imp (truthAt (.var 0)) (absent (.var 0) K))) := by
    have eq := congrArg (arrow (T.form (direct θ) (truthAt (.var 0))))
      (absentForm T τ X y K)
    exact Eq.mp (congrArg (HistoryRow L Γ (w.subst (Input.small X)) g) eq) (show HistoryRow L Γ (w.subst (Input.small X)) g
      (arrow (T.form (direct θ) (truthAt (.var 0)))
        (T.form (Pattern.replace (Input.small X) τ) (absent (.var 0) K))) from h6)
  let no := (((((((row.apply h0).apply h1).apply h2).apply h3).apply h4).apply n5).apply n6)
  exact ⟨no⟩

theorem refused (h : AtNode E k U fit Ξ τ w g y L Γ) :
    Nonempty (HistoryRow L Γ (w.subst (Input.small X)) g
      ((Rename.slot (Input.small X) (ForEngine.frame E k d (TreeSyntax.guard U))).form
        (direct (Structural.vector (reg τ X) y)) (accept code (registerNode (.var 0))).neg)) := by
  let q := scannerAt fit
  let S := Rename.slot (Input.small X) (ForEngine.frame E k d (TreeSyntax.guard U))
  let θ := Structural.vector (reg τ X) y
  have good := Structural.projected (Γ := Γ) E k U X (d := d)
  have room := (Slot.variableCapacity 29).fits S (Nat.max_le.mp fit.fits).2
  have r := Input.project (h.valid.valid 0 0) X h.src
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at r
  have val := directValid (Structural.valid y r)
  refine applyRule (τ := τ) (Ξ := Ξ) q code (keysOf finalSites) (FixedLookup.ordinary finalSites)
    (solve room (leaf d) (choices fit) (outer fit) _) good val h.env ?_
  intro A mem
  obtain ⟨r⟩ := h.stock A mem
  rw [Joint.Stock.entry,Rename.subForm] at r
  exact ⟨r⟩

theorem denyWith (op : Program 3)
    (banAt : ∀ {τ : Slots 2 31} {w g y : Term 2} {Γ : List (Formula 2)},
      AtNode E k U fit Ξ τ w g y L Γ →
      Nonempty (HistoryRow L Γ (w.subst (Input.small X)) g
        ((Rename.slot (Input.small X) (ForEngine.frame E k d (TreeSyntax.guard U))).form
          (direct (Structural.vector (reg τ X) y)) (accept op (registerNode (.var 0))).neg)))
    (cap : roomFor op ≤ d) : Denies E k U fit Ξ L (atom op) Z := by
  intro τ w g y Γ h ok
  let S := Rename.slot (Input.small X) (ForEngine.frame E k d (TreeSyntax.guard U))
  let θ := Structural.vector (reg τ X) y
  have r := Input.project (h.valid.valid 0 0) X h.src
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at r
  have val := directValid (Structural.valid y r)
  obtain ⟨no⟩ := banAt h
  let ban := no.cast (S.staticForm (direct θ) (accept op (registerNode (.var 0))).neg cap).symmEq
  let use := (Template.Standard.applyFixed val (fromEnv h.env)
    (move op (.var 0) (.var 1))).history L
  let hit := (use.apply ban).apply ((evaluate op h.env (reg τ X) y (elimAtom _ ok)).history L)
  unfold ForEngine.Outer.node
  rw [Structural.scopeNode _ _ _ y]
  exact ⟨hit.cast (pairMove 3 (pairMove 1 (S.staticTerm θ (registerNode (.var 0))
    (Nat.lt_of_lt_of_le (by decide : Slot.termPeak (registerNode (.var (n := 4) 0)) < 4) fit.wide))
    (.refl _)) (.refl _))⟩

theorem denies (cap : width ≤ d) : Denies E k U fit Ξ L (atom code) Z := by
  intro τ w g y Γ
  exact denyWith (σ := τ) (W := w) (G := g) (Y := y) (Γ := Γ) code (fun h => refused h) cap

end LibraryCheck

end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
