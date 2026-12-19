import TimeTravelZF.BoundaryTILiteralAdvance
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Reader
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open TreeScan.Travel.Agreement
open Literal (rep stepPair successorBody)
open Aux.Rows (vacant represents)
variable {q : Program 3} {i d g r : Term n}

def basic (q : Program 3) := eitherP witnessRule (eitherP unpackRule (eitherP (Keep.rule 2) q))
def scanner (q : Program 3) := extend (Literal.steps (basic q)) transferBooks

def rules (q : Program 3) : Literal.ObjectRules (scanner q) :=
  let paths := Literal.stepRules (basic q)
  ⟨retain paths.cut _, retain paths.clash _, retain paths.inst _⟩

def splitPath (q : Program 3) : Includes splitRule (scanner q) :=
  retain (.second (.second (.first .here))) _

def basePath {s : Program 3} (h : Includes s (basic q)) : Includes s (scanner q) :=
  retain (.second (.second (.second (.second (.second h))))) _

def zeroBody := (vacant 0).conj (represents .zero 0).neg
def emptyCode := val (n := n) (form (vacant 0))

def rowZero : Proof Δ (.eq (rep .zero 0) (val (form (represents .zero 0)))) := by
  have e := Literal.instanceQuote (Δ := Δ) 0 (represents (.var 0) 0)
  rw [F.instN,Rows.substRep] at e
  exact (Literal.plain .zero 0).eqTrans e.symmEq

def vac : Proof Δ (.eq emptyCode (Literal.formula .zero 0 (vacant 0))) :=
  Literal.unchanged .zero (ZF.Bisimulation.templates.translate (ZF.Omega.zero 0))

def zeroId : Proof Δ (.eq (val (form zeroBody)) (Literal.formula .zero 0 zeroBody)) := by
  have e := Literal.instanceQuote (Δ := Δ) 0 zeroBody
  have h (σ : Nat → Num) : (vacant 0).substN σ = vacant 0 :=
    substEmbed σ (ZF.Bisimulation.templates.translate (ZF.Omega.zero 0))
  simp only [zeroBody,F.instN,F.substN,h,Rows.substRep,subTerm] at e
  exact e

def baseChild (g : Term n) :=
  let a := Literal.formula .zero 0 (vacant 0)
  let b := Literal.formula .zero 0 (represents .zero 0).neg
  Literal.objectCell zeroBody 0 .zero g (TreeScan.terminal a b (Literal.objectContext zeroBody 0 .zero g))

theorem instZeroBody : zeroBody.inst 0 = zeroBody := by
  unfold zeroBody
  simp only [F.inst,F.rename,Rows.renameRep,Aux.Trace.Op.renVacant]
  rfl

def baseCheck (q : Program 3) (bound : Proof Δ (Internal.lower d .one))
    (h : Proof Δ (present g (tagTerm 8 (val (form zeroBody.ex)))))
    (pos : Proof Δ (present g emptyCode))
    (no : Proof Δ (present g (tagTerm 8 (rep .zero 0)))) :
    Proof Δ (Transfer.checked (scanner q) d (baseChild g) g) := by
  have fit : (zeroBody.inst 0).obj ≤ 1 := by rw [instZeroBody]; decide
  refine Literal.object zeroBody (rules q) (by decide : 0 < 1) fit bound ?_ ?_
  · exact Literal.member (mapTwo .nodeCode (.refl (.numeral 8))
      ((Encode.tag 10 (Encode.ident (form zeroBody))).eqTrans
        (mapTwo .nodeCode (.refl (.numeral 10)) zeroId))) h
  · have repEq := Literal.instanceQuote (Δ := Δ) 0 (represents .zero 0)
    rw [F.instN,Rows.substRep,subTerm] at repEq
    have neg := Literal.member (mapTwo .nodeCode (.refl (.numeral 8)) (rowZero.eqTrans repEq)) no
    refine Literal.terminalCheck (splitPath q) d (presentTail _ (Literal.member vac pos))
      (presentTail _ neg) ?_
    unfold Literal.objectContext
    rw [instZeroBody]
    exact presentHead _ _

end TimeTravelZF.Inaccessible.Induction.Transfer.Reader
