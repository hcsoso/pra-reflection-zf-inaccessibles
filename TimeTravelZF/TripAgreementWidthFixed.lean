import TimeTravelZF.TripAgreementWidthBooks

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler
open ObjectWalk.DiagonalRead (accepts widthTest)

def library (j : Nat) (lt : j < 13) (bound : Proof Δ (Internal.lower d (.numeral (Library.widthAt j)))) :
    Proof Δ (valid (lowered (Library.Encode.raw (Library.book j).tree (Library.book j).ctx)) d) :=
  change (Library.Encode.commute _ _).symmEq (.refl _)
    (book (Library.interior j) (Library.book j).ctx (Library.fixedValid j lt).2 bound)

def diagonal (d : Term n) : Proof Δ (accepts d Diag.bad) := by
  have fit := quotedForm (Δ := Δ) (o := 0) Source.failure (by decide)
    (fitOfGap (zeroAdd d))
  exact (mapTwo widthTest (.refl d) Diag.quoteBad.symmEq).eqTrans fit

def diagonalIndex (p d g t : Term n) (sc : Proof Δ (inScope d g))
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 1) (atFrame (.numeral 1) p d g) t))) :
    Proof Δ (fitsAt d (joinCode 0 p p)) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame (.numeral 1) p d g) (Fin.cases t Fin.elim0)
  have a := paramEq (Δ := Δ) (.numeral 1) p d g t
  have c := gammaEq (Δ := Δ) (.numeral 1) p d g t
  have e := fixedEq 2 (fixedEq 0 (binaryComp .pairCode _ _ xs a a))
  have tail := unaryComp .succ (.proj 1) xs (Δ := Δ) (.equation (.proj 1 xs))
  have val := guardValue (binaryComp .contextMember _ _ xs c e) tail
  have mem := Proof.conjLeft (guardFacts (liveEq val live))
  exact liveEq (negScope d _) (memberScope sc mem)

def reflexivityRow : Row 1 := by
  intro m Γ p d g t a b x s sc live _
  have h := diagonalIndex p d g t sc live
  have lt := Proof.conjLeft (Compare.bounds h)
  have out := (mapOne lowerCode (Diag.reflexivityEq (Δ := Γ) p g)).eqTrans (Diag.lowerTree _ _ _)
  exact change out.symmEq (.refl _) (cut (diagonal d)
    (keep (library 0 (by decide) (fitOfGap (zeroAdd d))))
    (cut (ObjectWalk.DiagonalRead.deny (render h))
      (instanceAt (replaceBound (.refl _) (mapOne .succ (pairFields.right _ _).symmEq) lt))
      (terminal (j := 0) _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))))

def fixedAxiom (j : Nat) (lt : j < 7) (u g d : Term n) :
    Proof Δ (valid (lowered (.binary Ax.compile (tagTerm j u) g)) d) :=
  change (Ax.fixedBuild j lt u g).symmEq (.refl _)
    (keep (library (j+6) (by omega) (fitOfGap (zeroAdd d))))

def Schema (j : Nat) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (d g k a : Term m),
    Proof Γ (fitsAt (Ax.limit j k) a) →
    Proof Γ (valid (lowered (.binary (Ax.proofP j) (pair k a) g)) d)

def axiomRow (sep : Schema 7) (rep : Schema 8) : Row 3 := by
  intro m Γ p d g t a b x s sc live _
  have h := Ax.facts (.numeral 3) p d g t live
  refine Ax.byAxiom (Proof.conjLeft h) ?_
  intro j lt
  refine .impIntro ?_
  let E := Formula.eq p (tagTerm j (tl p))
  have e : Proof (E :: Γ) E := assumeEq
  refine change (mapOne lowerCode (mapTwo Ax.compile e (.refl g))).symmEq (.refl _) ?_
  by_cases small : j < 7
  · exact fixedAxiom j small _ _ _
  have lo : 7 ≤ j := by omega
  have row : Schema j := by
    by_cases hj : j = 7
    · rw [hj]; exact sep
    · rw [show j = 8 by omega]; exact rep
  have v := syntaxPair (Δ := E :: Γ) j (tl p)
  have z := (mapOne axiomCode (e.eqTrans v)).eqTrans (Ax.schemaEq j lo lt _ _)
  have good := needLive (liveEq z (PRA.under E (.conjLeft h)))
  have out := (mapTwo Ax.compile v (.refl g)).eqTrans (Ax.schemaBuild j lo lt _ _)
  exact change (mapOne lowerCode out).symmEq (.refl _) (row d g _ _ good)

def rows (substitution : Row 2) (sep : Schema 7) (rep : Schema 8) :
    ∀ j, j < 11 → Row j
  | 0, _ => clashRow
  | 1, _ => reflexivityRow
  | 2, _ => substitution
  | 3, _ => axiomRow sep rep
  | 4, _ => freshRow
  | 5, _ => unpackRow
  | 6, _ => splitRow
  | 7, _ => witnessRow
  | 8, _ => instanceRow
  | 9, _ => doubleRow
  | 10, _ => cutRow
  | _+11, h => False.elim (by omega)

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
