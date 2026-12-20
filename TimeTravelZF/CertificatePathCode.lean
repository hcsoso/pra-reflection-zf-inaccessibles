import TimeTravelZF.CertificateCatalogueGate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathCode
open Program Stopping Coding PRLogic
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Lowering
open Inaccessible.Induction.Transfer
open TreeScan.Library (paths follow stepP)

def path (bs : List Bool) := listCode Bool.toNat bs.reverse
def extend (b : Bool) :=
  Lists.transform (Lists.append.apply₂ (.proj 0)
    (constNat 2 (listCode Bool.toNat [b])))

theorem extendEq (b : Bool) (es : List (List Bool)) :
    (extend b).eval (two (listCode path es) 0) = listCode path (es.map (b :: ·)) := by
  refine Lists.eval_transform _ path path (b :: ·) 0 ?_ es
  intro e
  rw [app₂,project,first₂,eval_constNat,path,Lists.eval_append,path,List.reverse_cons]

def join (op l r : Nat) :=
  let i := tag op
  let a := (extend false).eval (two l 0)
  let b := (extend true).eval (two r 0)
  node 0 (if i = 2 then Lists.append.eval (two a b)
    else if i = 1 then a else if i = 3 then a else if i = 6 then a else if i = 8 then a
    else 0)

def combine (op l r : Program 2) :=
  let atTag := fun i => equalP (tagP op) (constNat 2 i)
  let a := (extend false).apply₂ l (.zero 2)
  let b := (extend true).apply₂ r (.zero 2)
  nodeCode.apply₂ (.zero 2) (ifOne (atTag 2) (Lists.append.apply₂ a b)
    (ifOne (atTag 1) a (ifOne (atTag 3) a (ifOne (atTag 6) a (ifOne (atTag 8) a (.zero 2))))))

theorem combineEq (op l r : Program 2) (ρ : Fin 2 → Nat) :
    (combine op l r).eval ρ = join (op.eval ρ) (l.eval ρ) (r.eval ρ) := by
  simp only [combine,join,eval_ifOne,eval_equalP,eval_constNat,eval_tagP,app₂,eval_nodeCode]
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
    read (address t Γ) = listCode path (paths t) := by
  have z : path [] = 0 := rfl
  induction t generalizing Γ <;>
    simp [address,runCell,instruction,join,tag_node,paths,listCode_cons,listCode_nil,
      extendEq,Lists.eval_append, *]

def enumerate := scan.apply₁ Quotation.lowered

theorem enumerateEq (b : Book) :
    enumerate.eval (Fin.cases (program (Source.Quote.addr b.closed.proof [b.bad])) Fin.elim0) =
      listCode path (Volume.entries b) := by
  rw [enumerate,app₁,Quotation.loweredEq]
  exact readEq _ _

end TimeTravelZF.Arithmetic.Certificate.PathCode