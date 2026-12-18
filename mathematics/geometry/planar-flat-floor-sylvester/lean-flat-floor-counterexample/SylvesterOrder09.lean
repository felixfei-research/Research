import SylvesterOrderBase
import SylvesterBatch09
namespace Sylvester
set_option maxRecDepth 12000
theorem order09 : certified 80632 92512 batch09 := by
  constructor <;> decide +kernel
theorem len09 : batch09.length = 512 := by decide +kernel
end Sylvester
