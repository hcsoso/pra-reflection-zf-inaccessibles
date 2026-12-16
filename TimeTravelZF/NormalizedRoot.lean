import TimeTravelZF.NormalizedRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

/-- The operational scan is independent of the optional witness stack. -/
def rows (q : Program 3) := ∀ j, j < 11 → Constructor j (.zero 3) (normalized q)

def emptyTranslation : Proof Δ (.eq (translated .zero) .zero) :=
  imageNil (Source.render ZF.Bisimulation.templates)

def denialTranslation (a : Term n) :
    Proof Δ (.eq (translated (Script.denied a)) (deniedCtx (rendered a) .zero)) :=
  (imageCons (Source.render ZF.Bisimulation.templates) (negCode a) .zero).eqTrans
    (mapTwo .nodeCode (renderNeg a) emptyTranslation)

def normalizedRefutation {q : Program 3} (all : rows q) (p : Term n)
    (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (provesAt q (.unary (Source.compileWith Source.sourceBuilder) p) .zero) := by
  let f := ZF.ScriptStack.compiler Source.sourceBuilder
  have h := rootCertificate (make := fun _ => .zero 3) all p ok
  have out := (normalizedEq q p .zero .zero (.unary f p)
    (.unary (witnessCompiler (fun _ => .zero 3)) p)).symmEq.eqTrans h
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have e := unaryComp (Δ := Δ) lowerCode f xs (.refl _)
  exact transport e emptyTranslation.symmEq out

def conclusionAddress (p a : Term n) :=
  lowered (hd (Script.Certification.assembled Source.sourceBuilder Script.rules p
    (Script.firstState p (Script.denied a))))

def normalizedConclusion {q : Program 3} (all : rows q) (p a : Term n)
    (ok : Proof Δ (.eq (.binary checkZF p a) .one)) :
    Proof Δ (provesAt q (conclusionAddress p a) (deniedCtx (rendered a) .zero)) := by
  have h := conclusionRow (allConstructors (make := fun _ => .zero 3) all) p a ok
  have out := (normalizedEq q p .zero (Script.denied a) _ _).symmEq.eqTrans h
  exact transport (.refl _) (denialTranslation a).symmEq out

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
