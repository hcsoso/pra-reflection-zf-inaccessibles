import TimeTravelZF.CertificateControllerSlots

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Template (Row HistoryRow Ambient)
open FamilyCode (inner ready grade moving physical pages checks)
variable (z : Fields) (k : Nat) {A B : Formula 29}

def invoke (h : Proof [] A) : z.Fact k (z.localForm k A) :=
  Template.Standard.applyFixed (Template.Root.fields k width z.symbol) (z.opened k) h

def applyLocal (f : z.Fact k (z.localForm k (.imp A B))) (a : z.Fact k (z.localForm k A)) :
    z.Fact k (z.localForm k B) :=
  ⟨_,applyRow ((z.opened k).valid 0) (z.localOk k B) f.check a.check⟩

def useRows (h : Proof [] (.imp (ready k) (.imp (grade k) (.imp (moving k)
    (.imp (physical k) (.imp (pages k) (.imp (checks k) A))))))) :
    z.Fact k (z.localForm k A) := by
  let a := z.applyLocal k (z.invoke k h) (z.readyProof k)
  let b := z.applyLocal k a (z.gradeProof k)
  let c := z.applyLocal k b (z.movingProof k)
  let d := z.applyLocal k c (z.physicalProof k)
  let e := z.applyLocal k d (z.pagesProof k)
  exact z.applyLocal k e (z.checksProof k)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
