import TimeTravelZF.CounterPattern
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Template
open Rename
variable {m : Nat} {ρ u v : Rename.Slots n} {g b q r k : Term n}

open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger

def reflexive (d b : Term n) (mem : Proof Δ (present g (negCode (joinCode 0 p p)))) :
    Proof Δ (segment (TreeScan.push .one p) d g b .one) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame .one p d g) (Fin.cases b Fin.elim0)
  have a := paramEq (Δ := Δ) .one p d g b
  have c := gammaEq (Δ := Δ) .one p d g b
  have e := fixedEq 2 (fixedEq 0 (binaryComp .pairCode _ _ xs a a))
  have tail := unaryComp .succ (.proj 1) xs (Δ := Δ) (.equation (.proj 1 xs))
  have gate := guardValue (binaryComp .contextMember _ _ xs c e) tail
  exact leaf ((startRule (j := 1) (by decide) _ _ _ _).eqTrans
    (gate.eqTrans (guardPass _ mem))) (nodeLive _ _)

def replaceCode (x y q : Term n) := TreeScan.push (.numeral 2) (Counter.args x y q)

def replaceAt (tailStack : Term n) (fit : Proof Δ (fitsAt (.unary .succ d) q))
    (same : Proof Δ (present g (joinCode 0 x y)))
    (yes : Proof Δ (present g (.binary formulaInstantiate q x)))
    (no : Proof Δ (present g (negCode (.binary formulaInstantiate q y)))) :
    Proof Δ (segment (replaceCode x y q) d g tailStack .one) := by
  let k : Term n := .numeral 2
  let p : Term n := (Counter.args x y q)
  let t := tailStack
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have fr : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d g)) := .equation (.proj 0 xs)
  have tail : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have a : Proof Δ (.eq (.app Source.headP xs) x) :=
    (headParam _ _ _ _ _).eqTrans (pairFields.left _ _)
  have param : Proof Δ (.eq (.app Source.param xs) p) := paramEq _ _ _ _ _
  have c : Proof Δ (.eq (.app Source.gammaP xs) g) := gammaEq _ _ _ _ _
  have fields := (unaryComp .rightCode _ xs fr).eqTrans (pairFields.right _ _)
  have depth := (unaryComp .leftCode _ xs fields).eqTrans (pairFields.left _ _)
  have scripts := (unaryComp .rightCode _ xs param).eqTrans (pairFields.right _ _)
  have b := (unaryComp .leftCode _ xs scripts).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ xs scripts).eqTrans (pairFields.right _ _)
  have e := binaryComp .contextMember _ _ xs c (fixedEq 0 (binaryComp .pairCode _ _ xs a b))
  have pos := binaryComp .contextMember _ _ xs c (binaryComp formulaInstantiate _ _ xs body a)
  have neg := binaryComp .contextMember _ _ xs c (fixedEq 2 (binaryComp formulaInstantiate _ _ xs body b))
  have valid := binaryComp scopedZF _ _ xs (unaryComp .succ _ xs depth) body
  have checks := guardValue valid (guardValue e (guardValue pos (guardValue neg (unaryComp .succ _ xs tail))))
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs body)
    (.equation (.zero xs)) checks
  have ok := scopePass fit
  refine leaf ((startRule (j := 2) (by decide) _ _ _ _).eqTrans (eq.eqTrans ?_)) (nodeLive _ _)
  exact (passLive (.conjLeft ok)).eqTrans ((guardPass _ (.conjRight ok)).eqTrans
    ((guardPass _ same).eqTrans ((guardPass _ yes).eqTrans (guardPass _ no))))

def axiomValue (I : ZF.AxiomInstance) (ok : I.WellScoped) :
    Proof Δ (.eq (.unary axiomCode (.numeral I.code)) (shapeTerm 0 Term.numeral I.formula)) := by
  have h := Ground.unary (Δ := Δ) axiomCode I.code
  simp only [eval_axiomCode,ZF.AxiomInstance.decode_code,ite_eq_left ok] at h
  have r := Ground.binary (Δ := Δ) (fixedZF 2 I.formula) 0 0
  rw [eval_fixedZF] at r
  let xs : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  exact h.eqTrans (r.symmEq.eqTrans (Clauses.fixedSyntax xs I.formula))

def syntaxLive (A : ZF.Formula) :
    Proof Δ (nonzeroTerm (shapeTerm 0 Term.numeral A)) := by
  cases A <;> exact nodeLive _ _

def axiomLeaf (I : ZF.AxiomInstance) (ok : I.WellScoped) (d b : Term n)
    (mem : Proof Δ (present g (negCode (shapeTerm 0 Term.numeral I.formula)))) :
    Proof Δ (segment (TreeScan.push (.numeral 3) (.numeral I.code)) d g b .one) := by
  let p := Term.numeral (n := n) I.code
  let xs : Fin 2 → Term n := Fin.cases (atFrame (.numeral 3) p d g) (Fin.cases b Fin.elim0)
  have f := (unaryComp axiomCode Source.param xs (paramEq (Δ := Δ) _ _ _ _ _)).eqTrans
    (axiomValue I ok)
  have c := gammaEq (Δ := Δ) (.numeral 3) p d g b
  have tail := unaryComp .succ (.proj 1) xs (Δ := Δ) (.equation (.proj 1 xs))
  have gate := guardValue (binaryComp .contextMember _ _ xs c (fixedEq 2 f)) tail
  have e := ternaryComp .ifZero _ (.zero 2) _ xs f (.equation (.zero xs)) gate
  exact leaf ((startRule (j := 3) (by decide) _ _ _ _).eqTrans
    (e.eqTrans ((passLive (syntaxLive _)).eqTrans (guardPass _ mem)))) (nodeLive _ _)

end Template

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
