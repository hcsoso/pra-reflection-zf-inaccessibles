import TimeTravelZF.CertificateRecoverSkip

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Root
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Maximal (maximal finalRow further inside finalOk furtherOk memberOk)
variable {Δ : List (Formula 2)} {w x a c : Term 2}

def rawFurtherOk (k : Nat) (w x : Term 2) (L : HistoryInduction.Language)
    (ha : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ (well (.unary .succ w) (rawFurther k w x L a)) :=
  exOk (andOk (Maximal.edgeOk L w) (andOk (rawOk k w x 1 L.legal) (underExists ha)))

def noDeparture (k : Nat) (w x : Term 2) (L : HistoryInduction.Language)
    (G : Ambient Δ w) (ha : Proof Δ (well (.unary .succ w) a)) :
    Row Δ (.unary .succ w) (inside L G (Layout.amount k (RootCode.root w x 0)) a)
      (Assembly.neg (rawFurther k w x L a)) := by
  let b := Layout.amount k (RootCode.root w x 0)
  have h := Layout.amountOk (Γ := Δ) k (RootCode.rootOk w x 0)
  have r := rawFurtherOk k w x L ha
  have u := finalOk L h ha
  let F := G.push (exOk u)
  let B := F.up.push u
  let D := B.push r
  have ctx := D.valid 0
  have last := underPrefix (g := F.up.tail 0) [rawFurther k w x L a] ctx u
  have no := rightRow ctx (negOk (furtherOk L h ha)) last
  let step := convertFurther k w x L D ha ⟨_,premise (B.valid 0) r⟩
  have contradiction := applyRow ctx (bottomOk _) no
    (step.cast (Maximal.furtherEq L b a).symmEq).check
  let denied : Row Δ (.unary .succ w) (B.tail 0) (Assembly.neg (rawFurther k w x L a)) :=
    ⟨_,introArithmetic (B.valid 0) r (bottomOk _) contradiction⟩
  exact denied.context (mapTwo .nodeCode (.refl _) (F.shift 0).symmEq)

end TimeTravelZF.Arithmetic.Certificate.Template.Root

namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Template.Root (rawLegal rawFurther)
variable (z : Fields) (k : Nat)

def noDeparture : Template.Row hypotheses (.unary .succ width) (z.lastScope k)
    (Assembly.neg (rawFurther k width z.symbol (language k) (z.property k))) :=
  Template.Root.noDeparture k width z.symbol (language k) (ambient k) (z.propertyOk k .zero .zero)

def initial (c : Term 2) :=
  Maximal.existsCode (conj c
    (conj (rawLegal k width z.symbol 0 (language k).legal) (z.property k)))

def openSeed {c : Term 2} (r : Proof hypotheses (well (.unary .succ width) c))
    (h : Template.Row hypotheses width (assumptions k) (z.initial k c)) :
    Template.Row hypotheses width (assumptions k) (Maximal.existsCode (z.extensionBody k c)) :=
  Template.Root.convert k width z.symbol 0 (language k) (ambient k) r (z.propertyOk k .zero .zero) h

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
