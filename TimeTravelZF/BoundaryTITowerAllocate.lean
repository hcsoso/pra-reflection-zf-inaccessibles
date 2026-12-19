import TimeTravelZF.BoundaryTITowerSlot
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
namespace Tower
variable {G : Site n} {T : Signed.Formula}
open Deduction.Permanent
open Track.Batch (noteAt refAt images)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Aux.Replay (sourceGrade)

/-- All leaves can use one credit bound. Their saved references and
the numerical bindings in the notes are checked individually. -/
def Slot.allocated (G : Site n) (r : Slot n) (w f : Term n) :=
  let v := Annotation.frame r.note
  Formula.conj
    (Nested.pageAt G.level G.budget G.pages G.board G.table G.log f r.value r.note r.ref v r.images
      r.page r.level r.first r.second r.credit r.pastA r.pastB)
    (.conj (.eq (Env.nums v) (Env.nums w))
      (.conj (Internal.lower G.bound (.unary .succ (Links.number r.ref)))
        (.conj (.eq r.second (.unary .succ r.first)) (Internal.lower r.credit G.budget))))

def Slot.activate {r : Slot n} (pos : Position T i A)
    (room : Proof Δ (Internal.lower G.budget (.numeral (grade T + 2))))
    (h : Proof Δ (r.allocated G w (quoted σ A))) : Proof Δ (r.live G w (quoted σ A)) := by
  have page := Proof.conjLeft h
  have ticket := Proof.conjLeft page
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight ticket))
  have rest := Proof.conjRight (Proof.conjRight h)
  have fields := Proof.conjRight rest
  have needed := mapOne .succ (mapOne .succ (mapOne gradeCode eq.symmEq))
  have paid := replaceBound (.refl _) needed (extendBound (.conjRight fields) (price pos σ room))
  exact .conjIntro ticket (.conjIntro (.conjLeft (.conjRight h))
    (.conjIntro (.conjLeft rest) (.conjIntro (.conjLeft fields)
      (.conjIntro (.conjLeft (.conjRight page)) (.conjIntro (.conjRight (.conjRight page)) paid)))))

def allocation (G : Site n) (rows : Nat → Slot n) :
    Term n → (Nat → Num) → Term n → Nat → Signed.Formula → Formula n
  | _, _, _, _, .atom _ => .eq .zero .zero
  | w, σ, _, i, .neg B => (rows (i+3)).allocated G w (quoted σ B)
  | w, σ, z, i, .conj B C =>
    .conj (allocation G rows w σ (fst z) (i+2) B)
      (allocation G rows w σ (snd z) (i+2+(Answers.table B).length) C)
  | w, σ, z, i, .ex B =>
    allocation G rows (Env.extended true w (fst z)) (Aux.under σ) (snd z) (i+2) B

def install {w z : Term n} {σ : Nat → Num} {i : Nat}
    (rows : Nat → Slot n) (A : Signed.Formula) (pos : Position T i A)
    (room : Proof Δ (Internal.lower G.budget (.numeral (grade T + 2))))
    (data : Proof Δ (allocation G rows w σ z i A)) :
    Proof Δ (files G.level G.budget G.table G.pages G.board (snapshot G.level G.pages G.board)
      G.log G.bound (directory rows) w σ z i A) := by
  match A with
  | .atom _ => exact .refl _
  | .neg B => exact Slot.file (Slot.activate (r := rows (i+3)) (w := w) (σ := σ) pos.neg room data)
  | .conj B C =>
    exact .conjIntro (install rows B pos.left room (.conjLeft data))
      (install rows C pos.right room (.conjRight data))
  | .ex B => exact install rows B pos.ex room data
termination_by structural A

end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
