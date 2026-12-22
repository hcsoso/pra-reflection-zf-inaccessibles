import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedKeyDerive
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


open Dynamic.Session.PhysicalLaunch
open Dynamic.Session
open Slot (registerContext)
open Script.Scan (nonzeroTerm)
open FixedLookup.NumberGate (off)
namespace RawNumber
variable {a b c g l x y z : Term n} {q : Program 3} {S : Slot 2}

theorem splitLimit (a b d : Nat) (h : ceiling a b ≤ d) : a < d ∧ b < d :=
  Nat.max_le.mp h

theorem limits (cap : width ≤ d) :
    Slot.formulaPeak form < d ∧ Slot.formulaPeak (marked (.var (n := 4) 1)) < d :=
  splitLimit (Slot.formulaPeak form) (Slot.formulaPeak (marked (.var (n := 4) 1))) d cap

theorem denies (cap : width ≤ d) (ban : off (RawBind.siteKey (scannerAt fit)) (.var 0) ∈ Ξ) :
    Denies E k u fit Ξ L test Z := by
  intro τ w g y Γ h ok
  obtain ⟨launch⟩ := h.stock (Bridge.source (scannerAt fit) (.var 0))
    (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  obtain ⟨no⟩ := h.stock _ (List.mem_append_right _ (List.mem_append_right _ ban))
  let T := ForEngine.frame E k d (TreeSyntax.guard u)
  let S := Rename.slot (Input.small X) T
  have valid := Structural.projected (Γ := Γ) E k u X (d := d)
  have room := ((Slot.variableCapacity 29).fits S (Nat.max_le.mp fit.fits).2).lookup.book.room.scan
  have r := Input.project (h.valid.valid 0 0) X h.src
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at r
  have t := Structural.tableAt (Γ := Γ) E k u fit X
  have raw := take ok
  have edge : Proof Γ (Structural.edge true (Structural.addressAt u X) (TreeScan.lhs y)) :=
    .conjIntro raw.conjRight.conjRight.conjRight.conjRight
      (Structural.one (j := 8) (by decide) raw.conjRight.conjLeft h.mem)
  let a := Structural.active (L := L) room valid (Structural.validity u X) t h.env
    (Structural.valid y r) (leaf d) (choices fit) 2 (X := TreeScan.lhs y) rfl true edge
  rw [Structural.scopeSource _ _ _ _ y] at launch
  rw [scopeBan _ _ _ _ y] at no
  unfold node
  rw [Structural.scopeNode _ _ _ y]
  let pf := solve room.wide (limits cap).1 (scannerAt fit) (.var (n := 4) 0) (.var 1) (.var 2)
  exact ⟨derive (q := scannerAt fit) flag (RawBind.siteKey (scannerAt fit))
    (limits cap).2 pf room.wide valid h.env r launch no
    (ChoiceCode.elimAtom flag ok) a⟩

end RawNumber
end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
