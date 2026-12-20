import TimeTravelZF.CertificateQuotationTree

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Catalogue
open Program Stopping Coding PRLogic
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Lowering
open Inaccessible.Induction.Transfer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route

/-- Keep the term as well as the body so that the same enumeration
can be used when the journal distinguishes two applications. -/
def entry (e : Lookup.Entry) := pair (formulaCode e.1) e.2.code

def join (op l r : Nat) :=
  let i := tag op
  if i = 26 then node (unpair (body op)).1 0
  else if i = 2 then Lists.append.eval (two l r)
  else if i = 1 then l else if i = 3 then l else if i = 6 then l else if i = 8 then l
  else 0

def combine (op l r : Program 2) :=
  let atTag := fun i => equalP (tagP op) (constNat 2 i)
  ifOne (atTag 26) (nodeCode.apply₂ (leftCode.apply₁ (bodyP op)) (.zero 2))
    (ifOne (atTag 2) (Lists.append.apply₂ l r)
      (ifOne (atTag 1) l (ifOne (atTag 3) l (ifOne (atTag 6) l (ifOne (atTag 8) l (.zero 2))))))

theorem combineEq (op l r : Program 2) (ρ : Fin 2 → Nat) :
    (combine op l r).eval ρ = join (op.eval ρ) (l.eval ρ) (r.eval ρ) := by
  simp only [combine,join,eval_ifOne,eval_equalP,eval_constNat,eval_tagP,
    app₂,app₁,eval_nodeCode,eval_leftCode,eval_bodyP]
  rfl

def step : Program 2 :=
  let i : Program 2 := .proj 0
  let op := leftCode.apply₁ (rightCode.apply₁ (tagP i))
  let get := fun x => readTable.apply₃ i (.proj 1) x
  combine op (get (leftCode.apply₁ (bodyP i))) (get (rightCode.apply₁ (bodyP i)))

def scan := course step

theorem stepEq (s op g l r tab : Nat) :
    step.eval (two (Numeric.cell s op g l r) tab) =
      join op (readTable.eval (three (Numeric.cell s op g l r) tab l))
        (readTable.eval (three (Numeric.cell s op g l r) tab r)) := by
  simp only [step,combineEq,app₁,app₃,project,first₂,last₂,eval_tagP,eval_bodyP,
    Numeric.cell,tag_node,body_node,eval_leftCode,eval_rightCode,unpair_pair]

def read (v : Nat) := scan.eval (Fin.cases v Fin.elim0)

theorem runCell (s op g l r : Nat) :
    read (Numeric.cell s op g l r) = join op (read l) (read r) := by
  have hp : pair l r < Numeric.cell s op g l r := right_lt_node _ _
  have hl := Nat.lt_of_le_of_lt (left_le_pair l r) hp
  have hr := Nat.lt_of_le_of_lt (right_le_pair l r) hp
  unfold read scan
  rw [eval_course,stepEq,eval_readTable step hl,eval_readTable step hr]

theorem readEq (t : Tree) (Γ : Ctx) :
    read (address t Γ) = listCode entry (Unified.sites t) := by
  induction t generalizing Γ <;>
    simp [address,runCell,instruction,join,tag_node,body_node,unpair_pair,
      Unified.sites,entry,listCode_cons,listCode_nil, *]
  exact Lists.eval_append _ _ _

end TimeTravelZF.Arithmetic.Certificate.Catalogue