module

public import CQL.Math.LogObstruction
public import CQL.Math.LogDegree
public import CQL.Math.LogTrace

/-!
# An unconditional differential obstruction

All three interfaces are discharged over fields of characteristic zero.
The argument uses no analytic or definability input. In particular it
makes no assumption about transcendence of individual real numbers.
-/

namespace CQL.ExpTangent

public theorem field_obstruction (ι : Type*) [Fintype ι] : FieldObstruction ι :=
  obstruction_of_relation ι (fun J _ => logarithmicRelation J (rationalDegree J))

end CQL.ExpTangent
