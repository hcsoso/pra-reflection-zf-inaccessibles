import TimeTravelZF.CertificateLaunchTape

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Template.Boot (edge edgeOk)
variable (z : Fields) (k : Nat)

def predecessor := edge k width z.symbol
def Launch := z.LaunchCase k (z.predecessor k)
def launching := (ambient k).push (negOk (z.initialOk k (edgeOk k width z.symbol)))

def firstLegal : Template.Row hypotheses width ((z.launching k).tail 0)
    (Pattern.form (Template.Root.pair k width z.symbol) (Template.Boot.legal k)) :=
  Template.Boot.legalRow k width z.symbol (z.launching k)

def noLaunch : Template.Row hypotheses width ((z.launching k).tail 0)
    (Assembly.neg (z.initial k (z.predecessor k))) :=
  ⟨_,premise (surrounding k) (negOk (z.initialOk k (edgeOk k width z.symbol)))⟩

def proofInput : Template.Row hypotheses width ((z.launching k).tail 0) (source k) :=
  ⟨_,underPrefix (g := .zero)
    [Assembly.neg (z.initial k (z.predecessor k)), Assembly.neg conclusion]
    ((z.launching k).valid 0) (sourceOk k)⟩

def negativeInput : Template.Row hypotheses width ((z.launching k).tail 0)
    (Assembly.neg conclusion) :=
  ⟨_,underPrefix (g := context k) [Assembly.neg (z.initial k (z.predecessor k))]
    ((z.launching k).valid 0) (negOk checkedConclusion)⟩

def generated (launch : z.Launch k) (back : z.OpenCase k) :=
  (z.controllerPlan k (edgeOk k width z.symbol) launch (z.closeReturn k back)).generator

def checkedGenerator (launch : z.Launch k) (back : z.OpenCase k) :
    Proof [] (unaryLaw (Checked.checker k) (atArity (Target.statement k)) (z.generated k launch back)) :=
  z.fromController k (edgeOk k width z.symbol) launch (z.closeReturn k back)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
